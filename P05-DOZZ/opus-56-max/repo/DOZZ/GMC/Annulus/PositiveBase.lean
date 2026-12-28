module

public import DOZZ.GMC.Annulus.ClippedDyadic
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

/-- The exact polynomial exponent at the order used inside the rooted mass. -/
def gmcRootOrderExponent (γ q : ℝ) : ℝ :=
  2 * q + γ ^ 2 * q / 2 - γ ^ 2 * q ^ 2 / 2

/-- The sharp exponent remaining after the singular covariance insertion. -/
def gmcRootAnnularExponent (γ q : ℝ) : ℝ := gmcRootOrderExponent γ q - γ ^ 2 * q

/-- The root annular exponent is strictly positive at the next subcritical order. -/
theorem gmcRootAnnularExponent_pos {γ q : ℝ} (hγ : 0 < γ) (hq : 0 < q) (hcrit : q + 1 < 4 / γ ^ 2) :
    0 < gmcRootAnnularExponent γ q := by
  have hc  := (lt_div_iff₀ (sq_pos_of_pos hγ)).mp hcrit
  have hp : 0 < 2 - γ ^ 2 * (q + 1) / 2 := by nlinarith
  have he : gmcRootAnnularExponent γ q = q * (2 - γ ^ 2 * (q + 1) / 2) := by
    unfold gmcRootAnnularExponent gmcRootOrderExponent
    ring
  simp_all

/-- One finite reference first-moment constant for the entire dyadic calculation. -/
def gmcRootSubunitReference (R : ℝ) : ℝ≥0∞ :=
  1 + gmcReferenceMeasure (Metric.ball (0 : ℂ) R)

/-- Explicit innermost-disk comparison constant after discarding only a bounded positive
power of the cutoff radius. -/
def gmcRootInnerConstant (γ q R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (gmcRootOrderExponent γ q) * R ^ (-gmcRootOrderExponent γ q))

/-- Explicit geometric-series comparison constant for the active dyadic scales. -/
def gmcRootDyadicConstant (γ q R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (R ^ (-γ ^ 2 * q) * (2 : ℝ) ^ (γ ^ 2 * q)) *
    (1 - ENNReal.ofReal ((2 : ℝ) ^ (-gmcRootAnnularExponent γ q)))⁻¹

/-- The complete clipped-mass moment constant includes all three source pieces. -/
def gmcRootClippedConstant (γ q R : ℝ) : ℝ≥0∞ :=
  (gmcRootInnerConstant γ q R + ENNReal.ofReal (R ^ (-γ ^ 2 * q)) +
    gmcRootDyadicConstant γ q R) * gmcRootSubunitReference R

variable (R : ℝ)

/-- The reference factor is finite on every spatial radius. -/
theorem gmcRootSubunitReference_lt_top : gmcRootSubunitReference R < ∞ := by
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  exact ENNReal.add_lt_top.mpr (by simp)

/-- The continuous ball approximants have integral no larger than the actual open-ball mass. -/
theorem gmc_ball_approx_ofReal_integral_le_mass (μ : Measure ℂ) [IsFiniteMeasure μ] (z : ℂ) (n : ℕ) :
    ENNReal.ofReal (∫ x, openBallApprox z R n x ∂μ) ≤ μ (Metric.ball z R) := by
  have hnonneg x : 0 ≤ openBallApprox z R n x := (openBallApproxFun_bounds ..).1
  have hpoint x : ENNReal.ofReal (openBallApprox z R n x) ≤
      (Metric.ball z R).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    by_cases hx : x ∈ Metric.ball z R
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_one.mpr (openBallApproxFun_bounds ..).2
    · have hm : min 1 ((n : ℝ) * (R - ‖x - z‖)) ≤ 0 :=
        (min_le_right ..).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr (le_of_not_gt (by grind [Metric.mem_ball, dist_eq_norm]))))
      change ENNReal.ofReal (max ..) ≤ _
      simp_all
  rw [ofReal_integral_eq_lintegral_ofReal ((openBallApprox z R n).integrable (μ := μ)) (ae_of_all μ hnonneg)]
  have h := lintegral_mono (μ := μ) hpoint
  rwa [lintegral_indicator_const Metric.isOpen_ball.measurableSet, one_mul] at h

end DOZZ.Proofs
