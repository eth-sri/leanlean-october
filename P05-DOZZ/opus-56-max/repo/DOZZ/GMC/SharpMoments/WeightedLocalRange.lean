module

public import DOZZ.GMC.SharpMoments.WeightedScale
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.GMC.SharpMoments.CutoffConvergence
public import DOZZ.Statements.Complex.RealUpperTail
import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
import DOZZ.GMC.Moments.WeightedCutoffSubunit
import DOZZ.GMC.SharpMoments.MomentRange
import DOZZ.GMC.Moments.InversionCutoff
import DOZZ.GMC.SharpMoments.WeightedTransfer
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Points of the disk of radius `R / 4` about `3R / 4` lie in the annulus `R / 2 < |x| < R`. -/
theorem centerInsertion_annulus_norm_bounds {R : ℝ} (hR : 0 < R) {x : ℂ}
    (hx : x ∈ Metric.ball ( (3 * R / 4 : ℝ)  : ℂ) (R / 4)) :
    R / 2 < ‖x‖ ∧ ‖x‖ < R := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hc : ‖( (3 * R / 4 : ℝ)  : ℂ)‖ = 3 * R / 4 := by
    grind [Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖x‖ ≤ ‖x - ((3 * R / 4 : ℝ))‖ + ‖( (3 * R / 4 : ℝ)  : ℂ)‖ := by
    simpa using norm_add_le (x - ( (3 * R / 4 : ℝ)  : ℂ)) ( (3 * R / 4 : ℝ)  : ℂ)
  grind [norm_sub_le, sub_sub_cancel]

/-- Sharp one-root weighted local moment threshold. -/
theorem equatorGFF_GMC_weighted_local_moment_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {α : ℝ} (hα : α < Q γ) {p : ℝ} (hp : 0 < p) (z : ℂ) (r : ℝ) (hr : 0 < r) :
     weightedGmcBallMoment P M γ α z r p < ⊤  ↔
      p < min (4 / γ ^ 2) (2 / γ * (Q γ - α)) := by
  -- the charge bound `α < Q` only makes the insertion range nonempty
  constructor
  · intro hfin
    by_contra hnot
    rw [lt_min_iff, not_and_or, not_lt, not_lt] at hnot
    by_cases hp4 : p < 4 / γ ^ 2
    · obtain ⟨hα0, he⟩ := (show 0 < α ∧ (2 - γ * α) * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 ≤ 0 by
          have hQ : γ * Q γ = 2 + γ ^ 2 / 2 := by
            rw [Q]
            field_simp
          have h1 : Q γ - α ≤ γ * p / 2 := by
            have h := mul_le_mul_of_nonneg_left (hnot.resolve_left (not_le.mpr hp4)) (by positivity)
            have hl : γ / 2 * (2 / γ * (Q γ - α)) = Q γ - α := by
              field_simp
            linarith
          have h2 : γ * p / 2 < 2 / γ := by
            have h := mul_lt_mul_of_pos_left hp4 (by positivity : (0 : ℝ) < γ / 2)
            have hr : γ / 2 * (4 / γ ^ 2) = 2 / γ := by
              grind
            linarith
          have hQ2 : Q γ - 2 / γ = γ / 2 := by
            grind
          refine ⟨by linarith, ?_⟩
          rw [show (2 - γ * α) * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 =
              γ * p * ( Q γ - α  - γ * p / 2) by grind]
          apply mul_nonpos_of_nonneg_of_nonpos <;> grind)
      rw [show weightedGmcBallMoment P M γ α z r p = ⊤ by
          set ρ : ℝ := min r (1 / 8) with hρdef
          have hρ : 0 < ρ := lt_min hr (by norm_num)
          have hρ8 : ρ ≤ _ := min_le_right _ _
          have h0 : weightedGmcBallMoment P M γ α 0 ρ p = ⊤ := by
              let _  := hX.1
              by_contra hne
              have hge : weightedGmcBallMoment P M γ α 0 ρ p ≤
                  weightedGmcBallMoment P M γ α 0 ( 1 / 2  * ρ) p := by
                rw [gmc_weighted_ball_moment_scale (p := p) (c := 1 / 2) (R := ρ) γ hX (by norm_num) α hM (by norm_num) hρ (by linarith)]
                exact (one_mul _).symm.trans_le (by gcongr; exact ENNReal.one_le_ofReal.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) he))
              -- monotonicity in the radius gives the reverse inequality
              have hIhalf  := lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.rpow_le_rpow
                                                (lintegral_mono_set (Metric.ball_subset_ball (by linarith))) hp.le : weightedGmcBallMoment P M γ α 0 ( 1 / 2  * ρ) p ≤
                  weightedGmcBallMoment P M γ α 0 ρ p) (lt_top_iff_ne_top.mpr hne : weightedGmcBallMoment P M γ α 0 ρ p < ⊤)
              -- the half-radius mass is almost surely finite
              have hWhalf := gmc_weighted_mass_aemeasurable hX hγ hγ2 hM α 0 ( 1 / 2  * ρ)
              have hfin : ∀ᵐ ω ∂P, weightedGmcBallMass γ (M ω) α 0 ( 1 / 2  * ρ) < ⊤ := by
                filter_upwards [ae_lt_top' (hWhalf.pow_const p) hIhalf.ne] with ω hω
                by_contra hcon
                simp_all
              -- the annulus ball has almost surely positive mass
              have hstrict : weightedGmcBallMoment P M γ α 0 _ p <
                  weightedGmcBallMoment P M γ α 0 ρ p :=
                lintegral_strict_mono (NeZero.ne P) ((gmc_weighted_mass_aemeasurable hX hγ hγ2 hM α 0 ρ).pow_const p) hIhalf.ne (by
                  filter_upwards [hfin,  gmc_ball_mass_pos_ae hX hγ hγ2 hM ( (3 * ρ / 4 : ℝ)  : ℂ) (ρ / 4) (by positivity) ] with ω hω1 hω2
                  exact ENNReal.rpow_lt_rpow (lt_of_lt_of_le
                    (ENNReal.lt_add_right hω1.ne (mul_ne_zero (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hρ) ENNReal.ofReal_ne_top).ne' hω2.ne'))
                    (by
                      have hγα := (mul_pos hγ hα0)
                      set B : Set ℂ := Metric.ball _ _ with hB
                      calc ∫⁻ x in Metric.ball (0 : ℂ) ( 1 / 2  * ρ),
                              ENNReal.rpow (ENNReal.ofReal ‖x - 0‖) (-γ * α) ∂(M ω) +
                              ENNReal.rpow (ENNReal.ofReal ρ) (-γ * α) * (M ω) B ≤ ∫⁻ x in Metric.ball (0 : ℂ) ( 1 / 2  * ρ) ∪ B,
                              ENNReal.rpow (ENNReal.ofReal ‖x - 0‖) (-γ * α) ∂(M ω) := LE.le.trans_eq (by
                              gcongr
                              calc ENNReal.rpow (ENNReal.ofReal ρ) (-γ * α) * (M ω) B
                                  = ∫⁻ _x in B, ENNReal.rpow (ENNReal.ofReal ρ) (-γ * α) ∂(M ω) :=
                                    (setLIntegral_const _ _).symm
                                _ ≤ ∫⁻ x in B, ENNReal.rpow (ENNReal.ofReal ‖x - 0‖) (-γ * α) ∂(M ω) := by
                                    apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
                                    intro x hx
                                    rw [sub_zero]
                                    exact ennreal_rpow_antitone_of_nonpos
                                      (ENNReal.ofReal_le_ofReal (centerInsertion_annulus_norm_bounds hρ hx).2.le) (by linarith)) (lintegral_union Metric.isOpen_ball.measurableSet (by
                          rw [Set.disjoint_left]
                          intro x hx hxB
                          rw [Metric.mem_ball, dist_zero_right] at hx
                          have := (centerInsertion_annulus_norm_bounds hρ hxB).1
                          linarith)).symm
                        _ ≤ ∫⁻ x in Metric.ball (0 : ℂ) ρ, ENNReal.rpow (ENNReal.ofReal ‖x - 0‖) (-γ * α) ∂(M ω) :=
                            lintegral_mono_set (by
                          refine Set.union_subset (Metric.ball_subset_ball (by linarith)) ?_
                          intro x hx
                          rw [Metric.mem_ball, dist_zero_right]
                          exact (centerInsertion_annulus_norm_bounds hρ hx).2))) hp)
              grind
          have htr : weightedGmcBallMoment P M γ α 0 ρ p ≤ ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + (‖z‖ + ρ)))) / 2 * |p ^ 2 - p|)) * ENNReal.ofReal ((1 + (‖z‖ + ρ)) ^ 4) ^ |p| * weightedGmcBallMoment P M γ α z ρ p := by
              set T : ℝ≥0∞ := ENNReal.ofReal _ *
                  ENNReal.ofReal _ ^ |p| with hT
              have hmono : ∀ᵐ ω ∂P, Monotone fun N  => (∫⁻ x in Metric.ball (0 : ℂ) ρ,
                  (insertionTruncWeight γ α N (x - 0)) ∂M ω) ^ p := by
                refine Eventually.of_forall fun ω m n hmn => ENNReal.rpow_le_rpow ?_ hp.le
                apply lintegral_mono
                intro x
                simp only [coe_insertionTruncWeight]
                exact insertionTruncWeightE_mono γ α hmn
              exact le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (fun N =>
                       (gmc_setLIntegral_aemeasurable hX hγ hγ2 hM (measurable_coe_nnreal_ennreal.comp ((measurable_insertionTruncWeight γ α N).comp
                           (measurable_id.sub_const 0))) Metric.isOpen_ball.measurableSet).pow_const p) hmono (Eventually.of_forall fun ω =>
                                                                                            ((ENNReal.continuous_rpow_const ).tendsto _).comp
                                                                                              (insertionTrunc_mass_tendsto γ α (M ω) 0 ρ))) (by
                  intro N
                  refine (gmc_weighted_ball_moment_transfer hX hγ hγ2 0 hM ρ hρ hρ8 _ (measurable_insertionTruncWeight γ α N) (insertionTruncWeight_le γ α N) hp hp4 z (by positivity) (by simp) le_rfl).trans (mul_le_mul' le_rfl ?_)
                  apply lintegral_mono
                  intro ω
                  refine ENNReal.rpow_le_rpow ?_ hp.le
                  apply lintegral_mono
                  intro x
                  grind [coe_insertionTruncWeight, insertionTruncWeightE_le_weight])
          rw [h0] at htr
          apply top_unique
          rw [← show weightedGmcBallMoment P M γ α z ρ p = ⊤ by
              by_contra hne
              exact absurd htr (not_le.mpr (ENNReal.mul_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                                                                  (by simp)).lt_top (lt_top_iff_ne_top.mpr hne)))]
          exact lintegral_mono fun ω => ENNReal.rpow_le_rpow
            (lintegral_mono_set (Metric.ball_subset_ball (min_le_left _ _))) hp.le] at hfin
      grind
    · rw [show weightedGmcBallMoment P M γ α z r p = ⊤ by
          have hp := (not_lt.mp hp4)
          have hp0  := lt_of_lt_of_le (by positivity) hp
          set c : ℝ≥0∞ := min (ENNReal.rpow (ENNReal.ofReal (r / 4)) (-γ * α))
            (ENNReal.rpow (ENNReal.ofReal (3 * r / 4)) (-γ * α)) with hc
          apply top_unique
          calc ⊤ = c ^ p * gmcMassMoment P M (Metric.ball (z + (r / 2 : ℝ)) (r / 4)) p := by
                rw [gmc_ball_moment_eq_top_of_critical_le hX hγ hγ2 hM p (z + (r / 2 : ℝ)) (r / 4) (by positivity) hp, ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (by simp_all)) (by simp_all)).ne']
            _ = ∫⁻ ω, (c * M ω (Metric.ball (z + (r / 2 : ℝ)) (r / 4))) ^ p ∂P := by
                rw [lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg c
                 _ hp0.le,
                  lintegral_const_mul'' _ ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
                                             Metric.isOpen_ball.measurableSet).pow_const _)]
                rfl
            _ ≤ _ := by
                apply lintegral_mono
                intro ω
                exact ENNReal.rpow_le_rpow (show min (ENNReal.rpow (ENNReal.ofReal (r / 4)) (-γ * α)) (ENNReal.rpow (ENNReal.ofReal (3 * r / 4)) (-γ * α)) * ((M ω) : Measure ℂ) (Metric.ball (z + ((r / 2 : ℝ) : ℂ)) (r / 4)) ≤ weightedGmcBallMass γ ((M ω) : Measure ℂ) α z r by
                    set B : Set ℂ := Metric.ball _ _ with hB
                    calc _
                        = ∫⁻ _x in B, min (ENNReal.rpow (ENNReal.ofReal (r / 4)) (-γ * α))
                            (ENNReal.rpow (ENNReal.ofReal (3 * r / 4)) (-γ * α)) ∂((M ω) : Measure ℂ) := by
                          simp
                      _ ≤ _ := LE.le.trans (by
                            apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
                            intro x hx
                            obtain ⟨h1, h2⟩ := (show r / 4 ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 3 * r / 4 by
                                rw [Metric.mem_ball, dist_eq_norm] at hx
                                have hc : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
                                  grind [Complex.norm_real, Real.norm_eq_abs]
                                constructor
                                · have h2 : (r / 2 : ℝ) =  x - z  - (x - (z + (r / 2 : ℝ))) := by ring
                                  grind [norm_sub_le]
                                · rw [show x - z =  x - (z + (r / 2 : ℝ))  + (r / 2 : ℝ) by ring]
                                  grind [norm_add_le])
                            rcases le_or_gt 0 (-γ * α) with hs | hs
                            · refine (min_le_left _ _).trans ?_
                              exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) hs
                            · refine (min_le_right _ _).trans ?_
                              exact ennreal_rpow_antitone_of_nonpos (ENNReal.ofReal_le_ofReal h2) hs.le) (lintegral_mono_set (by
                        intro x hx
                        rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
                        have hc : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
                          grind [Complex.norm_real, Real.norm_eq_abs]
                        calc _ = ‖ x - (z + (r / 2 : ℝ))  + ((r / 2 : ℝ) : ℂ)‖ := by ring_nf
                          _ < r := (norm_add_le _ _).trans_lt (by linarith)))) hp0.le] at hfin
      grind
  grind [weightedGmcBallMoment_lt_top_of_sharp_range]

end DOZZ.Proofs
