module

public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import Mathlib.MeasureTheory.Group.Integral
public import DOZZ.GMC.Moments.GaussianFDD
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.OffCenterDecomposition
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace DOZZ.Proofs

/-- Circle coordinates whose closed circle lies in the unit disk. -/
abbrev localCircle := {p : ℂ × ℝ // ‖p.1‖ + Real.exp (-p.2) ≤ 1}

/-- Exterior pin potential for a circle, including a circle tangent to the equator. -/
theorem circle_pin_exterior (w : ℂ) (r : ℝ)
    (hw : Real.exp (-r) + 1 ≤ ‖w‖) :
    circleLogPotential ‖w‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ =
      Real.log ‖w‖ :=
  circleLogPotential_of_radii_le_distance hw

variable {z : ℂ} (hz : 2 ≤ ‖z‖) (p : localCircle)

include hz

/-- Translated admissible circles stay outside the equator at an allowed insertion center. -/
theorem localCircle_exterior :
    Real.exp (-p.val.2) + 1 ≤ ‖z + p.val.1‖ := by
  grind [norm_sub_norm_le, sub_add_cancel_left, norm_neg]

/-- Removing the same Gaussian origin from all translated circles cancels both pin terms. -/
theorem offCenter_unpinned_circle_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (q : localCircle) :
    covariance (fun ω => Xc ω (z + p.val.1) p.val.2 - Xc ω z 0)
      (fun ω => Xc ω (z + q.val.1) q.val.2 - Xc ω z 0) P =
        -circleLogPotential ‖p.val.1 - q.val.1‖₊
          ⟨Real.exp (-p.val.2), Real.exp_pos _⟩
          ⟨Real.exp (-q.val.2), Real.exp_pos _⟩ := by
  let  := hX.1
  have hzpin := circle_pin_exterior z 0 (by grind [Real.exp_zero])
  rw [covariance_fun_sub_fun_sub (hc.2.1 _ _) (hc.2.1 _ _) (hc.2.1 _ _) (hc.2.1 _ _), covariance_comm (fun ω => Xc ω z 0)
    _]
  simp at hzpin
  rw [(fun x y r => circleAverage_covariance x y hX r hc),
    (fun r => circleAverage_covariance _ z hX r hc),
    (fun r => circleAverage_covariance _ z hX r hc),
    offCenter_origin_variance X Xc hX hc z hz]
  simp only [add_sub_add_left_eq_sub, add_sub_cancel_left,
    neg_zero, Real.exp_zero, circle_pin_exterior (z + p.val.1) p.val.2
                     (localCircle_exterior hz p), circle_pin_exterior (z + q.val.1) q.val.2
                         (localCircle_exterior hz q), hzpin, show circleLogPotential ‖p.val.1‖₊
      ⟨Real.exp (-p.val.2), Real.exp_pos _⟩ ⟨1, by norm_num⟩ = 0 by
      simpa only [Real.log_one] using circleLogPotential_of_add_le (d := ‖p.val.1‖₊)
        ⟨Real.exp (-p.val.2), Real.exp_pos _⟩ ⟨1, by norm_num⟩ p.property, show circleLogPotential ‖q.val.1‖₊
      ⟨Real.exp (-q.val.2), Real.exp_pos _⟩ ⟨1, by norm_num⟩ = 0 by
      simpa only [Real.log_one] using circleLogPotential_of_add_le (d := ‖q.val.1‖₊)
        ⟨Real.exp (-q.val.2), Real.exp_pos _⟩ ⟨1, by norm_num⟩ q.property]
  ring

omit hz

/-- The common covariance gives the logarithmic cutoff time as the local variance. -/
theorem local_circle_self_potential :
    -circleLogPotential ‖p.val.1 - p.val.1‖₊
      ⟨Real.exp (-p.val.2), Real.exp_pos _⟩
      ⟨Real.exp (-p.val.2), Real.exp_pos _⟩ = p.val.2 := by
  simp [circleLogPotential_zero]

end DOZZ.Proofs
