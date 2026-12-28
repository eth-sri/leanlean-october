module

public import DOZZ.Correlations.Tails.OffCenterCircleLaw
public import DOZZ.Correlations.Tails.GaussianPinCopy
public import DOZZ.Correlations.Symmetry.CorrelatedScalarLimit
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.Moments.InversionKernelLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.Construction.RootedContinuousCutoff
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {z : ℂ} (hz : 2 ≤ ‖z‖)

include hz in
/-- The unshifted local circle variance retains the exact exterior normalization. -/
theorem offCenter_circle_self_covariance {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (p : localCircle) :
    covariance (fun ω => Xc ω (z + p.val.1) p.val.2)
      (fun ω => Xc ω (z + p.val.1) p.val.2) P =
        p.val.2 + 2 * Real.log ‖z + p.val.1‖ := by
  rw [ fun x y r => circleAverage_covariance x y hX r hc ]
  simp only [sub_self, nnnorm_zero, circleLogPotential_zero, max_self, Real.log_exp,
    neg_neg, circle_pin_exterior (z + p.val.1) p.val.2
     (localCircle_exterior hz p)]
  ring

/-- Pointwise regression coefficient of the residual local field on the equator pin. -/
def localPinCoefficient (z x : ℂ) : ℝ :=
  (Real.log ‖z + x‖ - Real.log ‖z‖) / (2 * Real.log ‖z‖)

include hz in
/-- Uniform first-order bound on the regression coefficient. -/
theorem local_pin_coefficient_bound {x : ℂ} (hx : ‖x‖ ≤ 1) :
    |localPinCoefficient z x| ≤ ‖x‖ / (2 * Real.log ‖z‖) := by
  unfold localPinCoefficient
  rw [abs_div, abs_of_pos (offCenter_pin_variance_pos z hz)]
  exact div_le_div_of_nonneg_right (offCenter_pin_potential_bound hz hx)
    (offCenter_pin_variance_pos z hz).le

/-- A finite measurable random scalar preserves convergence in measure on the source space. -/
theorem tendstoInMeasure_mul_left [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {g W : Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) P) (hW : AEStronglyMeasurable W P) (hfg : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P (fun n ω => W ω * f n ω) atTop (fun ω => W ω * g ω) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff fun n => hW.mul (hf n)).mpr
  intro ns hns
  obtain ⟨ks, hks, hae⟩ := (hfg.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ks, hks, ?_⟩
  filter_upwards [hae] with ω hω
  exact tendsto_const_nhds.mul hω

end DOZZ.Proofs
