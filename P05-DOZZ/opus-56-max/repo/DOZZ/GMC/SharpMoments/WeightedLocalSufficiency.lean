module

public import DOZZ.GMC.Moments.InversionCutoff
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.SharpMoments.BallScaling
import DOZZ.GMC.Moments.WeightedDyadic
import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (α : ℝ) (z : ℂ)
  (r : ℝ) (hr : 0 < r) {p : ℝ} (hp : 0 < p) (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - α)))

include hX hγ hγ2 hM

/-- Integrals of a fixed measurable function over a fixed measurable set against an `IsGMCOf`
version are a.e. measurable. -/
theorem gmc_setLIntegral_aemeasurable {f : ℂ → ℝ≥0∞} (hf : Measurable f) {s : Set ℂ} (hs : MeasurableSet s) :
    AEMeasurable (fun ω => ∫⁻ x in s, f x ∂M ω) P := by
  obtain ⟨N, hN, _, hMN⟩ := equatorGFF_GMC_measurable_version hX hγ hγ2 hM
  refine ((Measure.measurable_lintegral (hf.indicator hs)).comp hN).aemeasurable.congr ?_
  filter_upwards [hMN] with ω hω
  simp_all

/-- Weighted local masses of an `IsGMCOf` version are a.e. measurable. -/
theorem gmc_weighted_mass_aemeasurable :
    AEMeasurable (fun ω => weightedGmcBallMass γ (M ω) α z r) P :=
  gmc_setLIntegral_aemeasurable hX hγ hγ2 hM ((ENNReal.continuous_rpow_const ).measurable.comp
      (ENNReal.measurable_ofReal.comp (measurable_id.sub_const z).norm)) Metric.isOpen_ball.measurableSet

include hr hp hpRange

/-- Weighted local moments with a positive charge are finite in the sharp range on disks of
radius at most `1/8`. -/
theorem weightedGmcBallMoment_lt_top_of_pos_charge_small (hα : 0 < α) (hr8 : r ≤ 1 / 8) :
    weightedGmcBallMoment P M γ α z r p < ⊤ := by
  let _  := hX.1
  obtain ⟨C, -, hC⟩ := gmc_ball_moment_sharp_upper_center hX hγ z hγ2 hM (lt_min_iff.mp hpRange).1
  have hM :=  gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM 
  let qReal  := (1 / 2 : ℝ) ^ (( 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2  : ℝ) - γ * α * p)
  let shell (n : ℕ) (ω : Ω) := ENNReal.rpow (ENNReal.ofReal (r / (2 : ℝ) ^ (n + 1))) (-γ * α) *
                                 M ω (Metric.ball z (r / (2 : ℝ) ^ n))
  have hqNonneg : 0 ≤ qReal := Real.rpow_nonneg (by norm_num) _
  have hshellMeas n : AEMeasurable (shell n) P :=
    aemeasurable_const.mul (hM _ Metric.isOpen_ball.measurableSet)
  have hshellBound n : ∫⁻ ω, shell n ω ^ p ∂P ≤
      ENNReal.ofReal (C * (r / 2) ^ (-γ * α * p) * r ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) * ENNReal.ofReal qReal ^ n := by
    refine (show ∫⁻ ω, (ENNReal.rpow _ _ * M ω _) ^ p ∂P ≤ ENNReal.ofReal _ by
        have hball : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → gmcMassMoment .. ≤ ENNReal.ofReal _ :=  fun ρ hρ hρr => hC ρ hρ (hρr.trans hr8) 
        exact ((lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg _ _ hp.le).trans (lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
                                                                                                                 (hM _ Metric.isOpen_ball.measurableSet)))).trans_le (LE.le.trans_eq (by
           rw [show  ENNReal.rpow ..  ^ p = ENNReal.ofReal ((r / (2 : ℝ) ^ (n + 1)) ^ (-γ * α * p)) by rw [ENNReal.rpow_eq_pow, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos (by positivity)]]
           exact mul_le_mul' le_rfl (hball _ (by positivity) (div_le_self hr.le (one_le_pow₀ (by norm_num))))) (ENNReal.ofReal_mul (by positivity)).symm)).trans ?_
    grind [weightedDyadicSum_real_term, ENNReal.ofReal_mul', pow_nonneg, ENNReal.ofReal_pow]
  exact (lintegral_mono fun ω => ENNReal.rpow_le_rpow
          (weightedGmcBallMass_le_dyadic_charge_center z hγ hα hr (by linarith)) hp.le).trans_lt (weightedDyadicSum_lintegral_tsum_rpow_lt_top _ hshellMeas hp ENNReal.ofReal_ne_top (ENNReal.ofReal_lt_one.2 (Real.rpow_lt_one (by norm_num) (by norm_num) (by
rw [show 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 - γ * α * p = γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2 by
    rw [Q]
    grind]
exact weightedGmcMomentExponent_pos_of_sharp_range _ hγ hp hpRange))) hshellBound)

/-- Weighted local moments are finite in the sharp range at every center and radius. -/
theorem weightedGmcBallMoment_lt_top_of_sharp_range :
    weightedGmcBallMoment P M γ α z r p < ⊤ := by
  have hpBulk : p < _ := (lt_min_iff.mp hpRange).1
  rcases le_or_gt α 0 with hα | hα
  · apply weightedGmcBallMoment_lt_top_of_nonpos_charge <;> assumption
  rcases le_or_gt r (1 / 8) with hr8 | hr8
  · apply weightedGmcBallMoment_lt_top_of_pos_charge_small <;> assumption
  set ρ : ℝ := 1 / 8 with hρ
  set c : ℝ≥0∞ := ENNReal.ofReal (ρ ^ (-γ * α)) with hc
  have hW := gmc_weighted_mass_aemeasurable hX hγ hγ2 hM α z ρ
  have hB := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM (Metric.ball z r)
    Metric.isOpen_ball.measurableSet
  set L : ℝ≥0∞ := ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹ with hL
  calc _
      ≤ ∫⁻ ω, L * (weightedGmcBallMass γ (M ω) α z ρ ^ p +
          c ^ p * M ω (Metric.ball z r) ^ p) ∂P := by
        apply lintegral_mono
        intro ω
        exact (ENNReal.rpow_le_rpow (weightedGmcBallMass_le_inner_add_total z r ρ (mul_pos hγ hα) (by norm_num)) hp.le).trans ((ENNReal.rpow_add_le_mul_rpow_add_rpow' _ _ hp.le).trans_eq (by grind [ENNReal.mul_rpow_of_nonneg]))
    _ < ⊤ := Eq.trans_lt (by
          have hsum : AEMeasurable (fun ω => _ +
              c ^ p * _) P :=
            (hW.pow_const p).add ((hB.pow_const p).const_mul _)
          rw [lintegral_const_mul'' _ hsum, lintegral_add_left' (hW.pow_const p),
            lintegral_const_mul'' _ (hB.pow_const p)]
          rfl) (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _).ne.lt_top (ENNReal.add_lt_top.mpr
   ⟨weightedGmcBallMoment_lt_top_of_pos_charge_small hX hγ hγ2 hM α z ρ (by norm_num) hp hpRange hα le_rfl, ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top).lt_top (gmc_bounded_moment_lt_top hX hγ hγ2 hM p hpBulk Metric.isBounded_ball hp.le)⟩))

end DOZZ.Proofs
