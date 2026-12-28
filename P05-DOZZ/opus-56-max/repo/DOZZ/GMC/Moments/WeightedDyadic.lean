module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Order.Filter.AtTopBot.Ring
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Order.Monotone
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.Moments.ExactScaleBallMoment
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux

public section

open Filter MeasureTheory
open scoped Distributions ENNReal

namespace DOZZ.Proofs

variable {μ : Measure ℂ} {R : ℝ} (z : ℂ) {p : ℝ}

/-- Every positive radius strictly inside a reference disk lies in one dyadic shell. -/
theorem exists_dyadic_shell_index {d : ℝ} (hd : 0 < d) (hdR : d < R) :
    ∃ n , R / 2 ^ (n + 1) ≤ d ∧ d < R / 2 ^ n := by
  let q  := R / d
  have hq : 1 < q := by
    bound
  have hexists : ∃ n , q ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := (tendsto_atTop_atTop.mp (((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
                                        tendsto_natCast_atTop_atTop).congr' (Eventually.of_forall (Real.rpow_natCast 2)))) q
    tauto
  let n  := Nat.find hexists
  have hqpow : q ≤ _ ^ n := Nat.find_spec hexists
  have hnpos : 0 < n := by
    by_contra hn
    rw [Nat.eq_zero_of_not_pos hn, pow_zero] at hqpow
    linarith
  refine ⟨n - 1, ?_, ?_⟩
  · have hqmul : R ≤ _ * d := (div_le_iff₀ hd).mp hqpow
    have hbound : R / (2 : ℝ) ^ n ≤ d := (div_le_iff₀ (by positivity)).2 (by
      linarith)
    grind
  · have hprev' : _ ^ (n - 1) * d < R := (lt_div_iff₀ hd).mp (by
                                             apply lt_of_not_ge
                                             intro h
                                             have hmin := Nat.find_min' hexists h
                                             omega)
    exact (lt_div_iff₀ (by positivity)).2 (by linarith)

theorem ennreal_ofReal_rpow_of_pos {x : ℝ} (hx : 0 < x) :
    ENNReal.rpow (ENNReal.ofReal x) p = ENNReal.ofReal (x ^ p) := by
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.rpow_ne_top_of_ne_zero (by positivity) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top).1
  exact ((ENNReal.toReal_rpow ..).symm.trans (by rw [ENNReal.toReal_ofReal hx.le])).trans (by grind [ENNReal.toReal_ofReal, Real.rpow_nonneg])

/-- For `0 < p ≤ 1`, the `p`th power of a countable sum is bounded by the sum of the `p`th
powers. -/
theorem ennreal_rpow_tsum_le_tsum_rpow {ι : Type*} [Countable ι] (a : ι → ℝ≥0∞) (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑' i, a i) ^ p ≤ ∑' i,  a i  ^ p := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum, ENNReal.tsum_eq_iSup_sum]
  have hmono : Monotone _ := fun _ _ h =>
    ENNReal.rpow_le_rpow h hp.le
  rw [hmono.map_iSup_of_continuousAt
    ENNReal.continuous_rpow_const.continuousAt (ENNReal.zero_rpow_of_pos hp)]
  apply iSup_le
  intro s
  exact (show (∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s,  a i  ^ p by
      classical
      induction s using Finset.induction_on with
      | empty => simp [ENNReal.zero_rpow_of_pos hp]
      | @insert i s his ih =>
          rw [Finset.sum_insert his, Finset.sum_insert his]
          exact ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1 |>.trans
            (add_le_add_right ih _)).trans
    (le_iSup_of_le s le_rfl)

/-- Translation of a ball mass under the corresponding pushforward measure. -/
theorem measure_sub_pushforward_ball :
    Measure.map (fun x  => x - z) μ (Metric.ball 0 R) = μ (Metric.ball z R) := by
  rw [Measure.map_apply (measurable_sub_const z) Metric.isOpen_ball.measurableSet]
  congr 1
  ext x
  simp [dist_eq_norm]

/-- Dyadic upper bound for a negative-power insertion about an arbitrary center. -/
theorem weightedGmcBallMass_le_dyadic_charge_center {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hR : 0 < R) (hR1 : R ≤ 1) :
    weightedGmcBallMass γ μ α z R ≤
      ∑' n ,
        ENNReal.rpow (ENNReal.ofReal (R / 2 ^ (n + 1))) (-γ * α) *
          μ (Metric.ball z (R / 2 ^ n)) := by
  rw [show weightedGmcBallMass .. = weightedGmcBallMass γ (Measure.map (fun x  => x - z) μ) α 0 R by
      classical
      let f (x : ℂ) := ENNReal.rpow (ENNReal.ofReal ‖x - (0 : ℂ)‖) (-γ * α)
      rw [weightedGmcBallMass, weightedGmcBallMass,
        ← lintegral_indicator Metric.isOpen_ball.measurableSet,
        ← lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_map'  ((show Measurable f by
          dsimp [f]
          fun_prop).indicator Metric.isOpen_ball.measurableSet).aemeasurable 
        (by fun_prop)]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ Metric.ball z R
      · simp [hx, show x - z ∈ Metric.ball 0 R by simpa [dist_eq_norm] using hx, f]
      simp_all [dist_eq_norm]]
  simpa only [measure_sub_pushforward_ball] using   show weightedGmcBallMass .. ≤ ∑' n , ENNReal.rpow .. * (Measure.map (fun x  => x - z) μ) (Metric.ball 0 (R / (2 : ℝ) ^ n)) by
      let B : Set ℂ := Metric.ball 0 R
      let density (x : ℂ) := ENNReal.rpow (ENNReal.ofReal ‖x‖) (-γ * α)
      let coverTerm : ℕ → ℂ → ℝ≥0∞ := fun n =>
        (Metric.ball 0 (R / (2 : ℝ) ^ n)).indicator fun _ =>
         ENNReal.rpow (ENNReal.ofReal (R / (2 : ℝ) ^ (n + 1))) (-γ * α)
      have hpowerNeg  := mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) hα
      have hpoint x : B.indicator density x ≤ ∑' n , coverTerm n x := by
        by_cases hx : x ∈ B
        · by_cases hzero : x = 0
          · subst x
            have hcoef n : 1 ≤ ENNReal.rpow
                (ENNReal.ofReal (R / (2 : ℝ) ^ (n + 1))) (-γ * α) := by
              have hradpos : 0 < R / (2 : ℝ) ^ (n + 1) := by positivity
              calc
                1 =  ENNReal.ofReal (R / (2 : ℝ) ^ (n + 1))  ^ 0 := by simp
                _ ≤ _ :=
                  ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.mpr (LE.le.trans (by bound) hR1)) (by linarith)
            have hsumLower : _ ≤
                ∑' n , coverTerm n 0 := ENNReal.tsum_le_tsum fun n => by
              simpa [coverTerm, show (0 : ℂ) ∈ Metric.ball 0 (R / (2 : ℝ) ^ n) by simp_all] using hcoef n
            simp_all
          · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hzero
            obtain ⟨n, hlo, hhi⟩ := exists_dyadic_shell_index hnorm (by simpa [B] using hx)
            have hpow : _ ≤
                _ ^ (-γ * α) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
            have hden : density x ≤ ENNReal.rpow
                (ENNReal.ofReal (R / (2 : ℝ) ^ (n + 1))) (-γ * α) := by
              change ENNReal.rpow _ _ ≤ _
              rw [ennreal_ofReal_rpow_of_pos hnorm, ennreal_ofReal_rpow_of_pos (by positivity)]
              gcongr
            have hcover : coverTerm n x = ENNReal.rpow
                (ENNReal.ofReal (R / (2 : ℝ) ^ (n + 1))) (-γ * α) := by
              simp_all [coverTerm]
            calc
              _ = density x := by simp [hx]
              _ ≤ _ := LE.le.trans (by grind) (ENNReal.le_tsum  n)
        · simp [hx]
      calc
        _ = ∫⁻ x, B.indicator .. ∂ Measure.map (fun x  => x - z) μ  := by
          simp [weightedGmcBallMass, ← lintegral_indicator Metric.isOpen_ball.measurableSet, B, density]
        _ ≤ _ := ((lintegral_mono hpoint).trans_eq (by
    rw [lintegral_tsum]
    intro n
    exact (measurable_const.indicator  Metric.isOpen_ball.measurableSet ).aemeasurable)).trans_eq (by
              congr 1
              funext n
              rw [show coverTerm n = (Metric.ball 0 _).indicator
                _ by rfl, lintegral_indicator_const  Metric.isOpen_ball.measurableSet ]) 

end DOZZ.Proofs
