module

public import DOZZ.GMC.Annulus.PositiveBase
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
import DOZZ.GMC.Annulus.ClippedDyadic
import DOZZ.GMC.Annulus.CutoffScale
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
import DOZZ.GMC.Moments.WeightedDyadic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Moments.RegularizedScale
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {γ q p : ℝ} (hγ : 0 < γ) (hp : 0 ≤ p)
  (hcrit : p < 4 / γ ^ 2) {R : ℝ} {C : ℝ≥0∞}
  (hRef : ∀ r : ℝ, 0 ≤ r → gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 R) q ≤ C)
  (hR : 0 < R) {t : ℝ} (hRsmall : R ≤ 1 / 8)

include hX hXc hRef hR hRsmall in
/-- A preceding cutoff-uniform reference estimate transfers to every active local ball.
The rescaled reference cutoff is nonnegative because its circle radius is at most R. -/
theorem regularizedGMC_local_ball_moment_upper_of_reference {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) (hcut : Real.exp (-t) ≤ s) {z : ℂ} (hz : ‖z‖ ≤ R) :
    gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball z s) q ≤
      ENNReal.ofReal ((s / R) ^  gmcRootOrderExponent γ q ) * C := by
  have hscaleCircle : Real.exp (-(t + Real.log (s / R))) = Real.exp (-t) * (R / s) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (s / R)),
      Real.exp_log (by positivity), inv_div]
  have hm : Real.exp (-t) * (R / s) ≤ R := by
    have h := mul_le_mul_of_nonneg_right hcut (div_nonneg hR.le hs.le)
    have he : s * (R / s) = R := by field_simp
    linarith
  rw [regularizedGMC_local_ball_moment_scale hX γ hXc hR q z hs hsR (by linarith) (by linarith) (by linarith) (by linarith)]
  exact mul_le_mul' le_rfl (hRef _ (neg_nonpos.mp (Real.exp_le_one_iff.mp (by linarith))))

/-- The explicit higher-order dyadic constant obtained by Minkowski and a geometric series. -/
def gmcRootHigherDyadicConstant (γ q R : ℝ) (C : ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal (R ^ (-γ ^ 2 * q) * (2 : ℝ) ^ (γ ^ 2 * q)) ^ (1 / q) *
    (1 - ENNReal.ofReal ((2 : ℝ) ^ (-gmcRootAnnularExponent γ q)) ^ (1 / q))⁻¹ * C ^ (1 / q)) ^ q

include hX hXc hRef hR hRsmall hγ in
/-- The inner cutoff disk also consumes exactly the preceding uniform reference bound. -/
theorem regularizedGMC_root_inner_moment_uniform_of_reference (hq : 0 < q) (hcrit : q + 1 < 4 / γ ^ 2) (hcut : 2 * Real.exp (-t) ≤ R) {u : ℂ} (hu : ‖u‖ ≤ R) :
     ∫⁻ ω, (ENNReal.ofReal ( Real.exp (-t)  ^ (-γ ^ 2)) *
      regularizedGMC P Xc γ t ω (Metric.ball u (2 * Real.exp (-t)))) ^ q ∂P  ≤
        gmcRootInnerConstant γ q R * C := by
  let δ := Real.exp (-t)
  let ξ := gmcRootOrderExponent γ q
  have hδ : 0 < δ := Real.exp_pos _
  rw [show  ∫⁻ ω, (ENNReal.ofReal (δ ^ (-γ ^ 2)) *
      regularizedGMC P Xc γ t ω _) ^ q ∂P  =
      ENNReal.ofReal _ *
        gmcMassMoment P _ (Metric.ball u (2 * δ)) q by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hδ _),
        ← Real.rpow_mul hδ.le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl]
  have h := mul_le_mul' (le_refl (ENNReal.ofReal (δ ^ (-γ ^ 2 * q)))) (regularizedGMC_local_ball_moment_upper_of_reference hX hXc hRef hR hRsmall (by positivity) hcut (by linarith) hu)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show δ ^ (-γ ^ 2 * q) * ( 2 * δ  / R) ^ ξ =
      (2 : ℝ) ^ ξ * R ^ (-ξ) * δ ^ (ξ - γ ^ 2 * q) by
      grind [Real.div_rpow, Real.mul_rpow, Real.rpow_neg, sub_eq_add_neg, Real.rpow_add]] at h
  exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (Real.rpow_le_one hδ.le (by linarith)
                                                                          (gmcRootAnnularExponent_pos hγ hq hcrit).le) (by positivity)).trans_eq (mul_one _))) le_rfl)

/-- A finite three-piece power bound for the inner, outer and dyadic contributions. -/
theorem gmc_root_three_piece_rpow_le (a b c : ℝ≥0∞) (hq : 0 ≤ q) :
    (a + b + c) ^ q ≤ 3 ^ q * (a ^ q + b ^ q + c ^ q) := by
  let f  := ![a, b, c]
  simpa [f, Fin.sum_univ_succ, add_assoc] using  ennreal_finset_sum_rpow_le_card_rpow_sum q Finset.univ (by simp) f hq

/-- Explicit complete clipped-root constant in the higher-order step. -/
def gmcRootHigherClippedConstant (γ q R : ℝ) (C : ℝ≥0∞) : ℝ≥0∞ :=
  (3 : ℝ≥0∞) ^ q * (gmcRootInnerConstant γ q R * C +
    ENNReal.ofReal (R ^ (-γ ^ 2 * q)) * C + gmcRootHigherDyadicConstant γ q R C)

include hX hXc hR hRsmall hγ hcrit

/-- The higher-order root step preserves cutoff uniformity. Its sole moment input is the
proved preceding order `p-1`, on the actual same source field and reference disk. -/
theorem regularizedGMC_reference_moment_uniform_of_preceding_order (hp : 2 ≤ p) (hC : C < ∞) (hRef : ∀ r , 0 ≤ r →
      gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 R) (p - 1) ≤ C) :
    ∃ B , B < ∞ ∧ ∀ t , 0 ≤ t →
      gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball 0 R) p ≤ B := by
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  let T  := Real.log (2 / R)
  have hchart : ∀ x ∈ Metric.ball (0 : ℂ) R, _ ≤ R := fun x hx => (show ‖x‖ < R by simp_all).le
  refine ⟨ ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R * (p - 1))) *
   (gmcRootHigherClippedConstant γ (p - 1) R C * gmcReferenceMeasure (Metric.ball 0 R))  +   gmcReferenceMeasure (Metric.ball (0 : ℂ) R)  ^ p *
       ENNReal.ofReal (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder R))) , ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                         (ENNReal.mul_lt_top (by
      have hq : 0 <  p - 1  :=  by linarith 
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (by simp))
        (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC⟩,
            by
          apply lt_top_iff_ne_top.mpr
          apply ENNReal.rpow_ne_top_of_nonneg hq.le
          exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
            (ENNReal.inv_ne_top.mpr fun h => (not_le_of_gt (ENNReal.rpow_lt_one (gmc_clipped_dyadic_ratio_lt_one γ _ hγ hq (by linarith)) (one_div_pos.mpr hq))) (tsub_eq_zero_iff_le.mp h))) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC.ne)⟩))
                           (by simp)), ENNReal.mul_lt_top
                             (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)))
                             ENNReal.ofReal_lt_top⟩, ?_⟩
  intro t ht
  by_cases hcut : 2 * Real.exp (-t) ≤ R
  · exact ((regularizedGMC_positive_moment_le_clipped hX hXc γ hR.le t p ht Metric.isOpen_ball.measurableSet (by linarith) hchart).trans (mul_le_mul' le_rfl (by
        calc
          _ ≤ ∫⁻ _u in Metric.ball (0 : ℂ) R,
              gmcRootHigherClippedConstant γ (p - 1) R C ∂gmcReferenceMeasure := by
            apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
            intro u hu
            have hq : 1 ≤  p - 1  :=  by linarith 
            have hu  :=  hchart u hu 
            have hq0 : 0 <  p - 1  := lt_of_lt_of_le zero_lt_one hq
            let I (ω : Ω) := ENNReal.ofReal ( Real.exp (-t)  ^ (-γ ^ 2)) *
  regularizedGMC P Xc γ t ω (Metric.ball u (2 * Real.exp (-t)))
            let O (ω : Ω) := ENNReal.ofReal (R ^ (-γ ^ 2)) *
  regularizedGMC P Xc γ t ω (Metric.ball 0 R)
            have hI : Measurable  fun ω =>  I ω  ^ (p - 1)  :=
              ENNReal.continuous_rpow_const.measurable.comp (measurable_const.mul
                ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
                  (regularizedGMC_measurable γ t hX hXc)))
            exact LE.le.trans (by
                    apply lintegral_mono
                    intro ω
                    exact (ENNReal.rpow_le_rpow (gmc_clipped_mass_le_dyadic _ γ hR u _ (Real.exp_pos _)) hq0.le).trans (gmc_root_three_piece_rpow_le _ _ _ hq0.le)) (Eq.trans_le (by
               have hIO : AEMeasurable (fun ω =>  _ +  O ω  ^ (p - 1)) P := (hI.add (ENNReal.continuous_rpow_const.measurable.comp (measurable_const.mul
                                                                                        ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
                                                                                          (regularizedGMC_measurable γ t hX hXc))))).aemeasurable
               rw [lintegral_const_mul' _ _ (by simp),
                 lintegral_add_left' hIO, lintegral_add_left' hI.aemeasurable]) (mul_le_mul' le_rfl (add_le_add (add_le_add
          (regularizedGMC_root_inner_moment_uniform_of_reference hX hXc hγ hRef hR hRsmall hq0 (by linarith) hcut hu) (by
                simp only [O, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
                  ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_mul hR.le]
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                exact mul_le_mul' le_rfl (hRef t ht)))
          (show  ∫⁻ ω, (∑' n , gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω) γ R (Real.exp (-t)) u n) ^ (p - 1) ∂P  ≤ gmcRootHigherDyadicConstant γ (p - 1) R C by
                have hq0 : 0 <  p - 1  := lt_of_lt_of_le zero_lt_one hq
                let F (n : ℕ) (ω : Ω) := gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω) γ R (Real.exp (-t)) u n
                let a  := ENNReal.ofReal ((2 : ℝ) ^ (-gmcRootAnnularExponent γ (p - 1)))
                have hF n : AEMeasurable (F n) P :=
                  (measurable_regularizedGMC_clipped_dyadic_term (R := R) (t := t) hX γ hXc ..).aemeasurable
                have hb n : (∫⁻ ω,  F n ω  ^ (p - 1) ∂P) ^ (1 / (p - 1)) ≤
                     ENNReal.ofReal (R ^ (-γ ^ 2 * (p - 1)) * (2 : ℝ) ^ (γ ^ 2 * (p - 1)))  ^ (1 / (p - 1)) * (a ^ (1 / (p - 1))) ^ n * C ^ (1 / (p - 1)) := by
                  have h := ENNReal.rpow_le_rpow
                    (show  ∫⁻ ω,  gmcClippedDyadicTerm ..  ^ (p - 1) ∂P  ≤ ENNReal.ofReal _ * ENNReal.ofReal ((2 : ℝ) ^ (-gmcRootAnnularExponent ..)) ^ n * C by
                      by_cases ha : Real.exp (-t) ≤ gmcDyadicRadius R n
                      · have hn1 : 0 < gmcDyadicRadius R (n + 1) := by unfold gmcDyadicRadius; positivity
                        rw [show  ∫⁻ ω,  gmcClippedDyadicTerm _
                            γ R (Real.exp (-t)) u n  ^ (p - 1) ∂P  =
                            ENNReal.ofReal _ *
                              gmcMassMoment .. by
                            simp only [gmcClippedDyadicTerm, ite_eq_left ha, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
                              ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hn1 _), ← Real.rpow_mul hn1.le]
                            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                            rfl]
                        have h := mul_le_mul' (le_refl (ENNReal.ofReal ( gmcDyadicRadius R (n + 1)  ^ (-γ ^ 2 * (p - 1))))) (regularizedGMC_local_ball_moment_upper_of_reference hX hXc hRef hR hRsmall (by unfold gmcDyadicRadius; positivity) (by
                                                                                                                unfold gmcDyadicRadius
                                                                                                                bound) ha hu)
                        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), gmc_dyadic_weight_scale_eq_geometric γ _ hR ..,
                          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)] at h
                        assumption
                      simp [gmcClippedDyadicTerm, ite_eq_right ha, ENNReal.zero_rpow_of_pos hq0]) (one_div_pos.mpr hq0).le
                  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le,
                    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le] at h
                  have he : (a ^ n) ^ (1 / (p - 1)) = (a ^ (1 / (p - 1))) ^ n := by
                    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
                    ring_nf
                  grind
                exact (lintegral_tsum_rpow_le_root_moments_power F _ hq hF).trans
                  (ENNReal.rpow_le_rpow (by
                    have h := ENNReal.tsum_le_tsum hb
                    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at h
                    assumption) hq0.le)))))
          _ = _ := by simp))).trans (le_add_of_nonneg_right zero_le)
  · exact (regularizedGMC_coarse_chart_moment_upper hX γ hXc p (by linarith) T hR.le Metric.isOpen_ball.measurableSet hchart ht (by
        have he : Real.exp (-T) = R / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        exact (neg_lt_neg_iff.mp (Real.exp_lt_exp.mp (by linarith))).le)).trans
        (le_add_of_nonneg_left zero_le)

/-- Integer-interval induction closes every strictly subcritical positive reference moment
above one, uniformly in the actual circle cutoff. -/
theorem regularizedGMC_reference_positive_moment_uniform (hp : 1 < p) :
    ∃ C , C < ∞ ∧ ∀ t , 0 ≤ t →
      gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball 0 R) p ≤ C := by
  obtain ⟨n, hn⟩ := exists_nat_gt p
  exact (show ∀ n : ℕ, ∀ p : ℝ, 1 < p → p ≤ n + 2 → p < 4 / γ ^ 2 →
      ∃ C , C < ∞ ∧ ∀ t : ℝ, 0 ≤ t →
        gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball 0 R) p ≤ C by
      intro n
      induction n with
      | zero =>
        intro p hp hp2 hcrit
        let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
        let T  := Real.log (2 / R)
        refine ⟨ ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R * (p - 1))) *
         (gmcRootClippedConstant γ _ R * gmcReferenceMeasure (Metric.ball 0 R))  +   gmcReferenceMeasure (Metric.ball (0 : ℂ) R)  ^ p *
             ENNReal.ofReal (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder R))) , ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                               (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
                                                ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
                                                  ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                                              (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr fun h => (not_le_of_gt (gmc_clipped_dyadic_ratio_lt_one γ (p - 1) hγ (by linarith) (by linarith))) (tsub_eq_zero_iff_le.mp h)))⟩) (gmcRootSubunitReference_lt_top R)) (by simp)), ENNReal.mul_lt_top
                                   (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)))
                                   ENNReal.ofReal_lt_top⟩, ?_⟩
        intro t ht
        by_cases hcut : 2 * Real.exp (-t) ≤ R
        · exact (show gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball 0 R) p ≤ ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R * (p - 1))) * (gmcRootClippedConstant γ (p - 1) R * gmcReferenceMeasure (Metric.ball 0 R)) by
              have hp2 : p ≤ 2 :=  by grind 
              have hchart : ∀ x ∈ Metric.ball (0 : ℂ) R, _ ≤ R := fun x hx => (show ‖x‖ < R by simp_all).le
              exact (regularizedGMC_positive_moment_le_clipped (P := P) (X := X) (Xc := Xc) (R := R) (O := Metric.ball 0 R) hX hXc γ hR.le t p ht Metric.isOpen_ball.measurableSet hp hchart).trans (mul_le_mul' le_rfl (by
                  calc
                    _ ≤ ∫⁻ _u in Metric.ball (0 : ℂ) R, gmcRootClippedConstant γ (p - 1) R ∂gmcReferenceMeasure := by
                      apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
                      intro u hu
                      have hq : 0 <  p - 1  :=  by linarith 
                      have hq1 :  p - 1  ≤ 1 :=  by linarith 
                      have hu : ‖u‖ ≤ R :=  hchart u hu 
                      let I (ω : Ω) := ENNReal.ofReal ( Real.exp (-t)  ^ (-γ ^ 2)) *
            regularizedGMC P Xc γ t ω (Metric.ball u (2 * Real.exp (-t)))
                      let O (ω : Ω) := ENNReal.ofReal (R ^ (-γ ^ 2)) *
            regularizedGMC P Xc γ t ω (Metric.ball 0 R)
                      have hI : Measurable  fun ω =>  I ω  ^ ( p - 1  : ℝ)  :=
                        ENNReal.continuous_rpow_const.measurable.comp (measurable_const.mul
                          ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
                            (regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) γ t hX hXc)))
                      have hb :  ∫⁻ ω,  O ω  ^ ( p - 1  : ℝ) ∂P  ≤
                          ENNReal.ofReal (R ^ (-γ ^ 2 * ( p - 1  : ℝ))) * gmcRootSubunitReference R := by
                        simp only [O, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
                          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _), ← Real.rpow_mul hR.le]
                        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                        exact mul_le_mul' le_rfl (regularizedGMC_subunit_moment_uniform (P := P) (X := X) (Xc := Xc) hX γ ( p - 1  : ℝ) hXc hq.le hq1 _ t Metric.isOpen_ball.measurableSet)
                      exact LE.le.trans (by
                              apply lintegral_mono
                              intro ω
                              have h := ENNReal.rpow_le_rpow (gmc_clipped_mass_le_dyadic (R := R) (δ := Real.exp (-t)) (regularizedGMC P Xc γ t ω) γ hR u (Metric.ball 0 R) (Real.exp_pos _)) hq.le
                              exact h.trans ((ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1).trans
                                (add_le_add (ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1) le_rfl))) ((Eq.trans_le (by
               have hIO : AEMeasurable (fun ω => _ +  O ω  ^ ( p - 1  : ℝ)) P := (hI.add (ENNReal.continuous_rpow_const.measurable.comp (measurable_const.mul
                                                                                            ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
                                                                                              (regularizedGMC_measurable (P := P) (X := X) (Xc := Xc) γ t hX hXc))))).aemeasurable
               rw [lintegral_add_left' hIO, lintegral_add_left' hI.aemeasurable]) (add_le_add (add_le_add (show  ∫⁻ ω, (ENNReal.ofReal ( Real.exp (-t)  ^ (-γ ^ 2)) * regularizedGMC P Xc γ t ω (Metric.ball u (2 * Real.exp (-t)))) ^ ( p - 1  : ℝ) ∂P  ≤ gmcRootInnerConstant γ ( p - 1  : ℝ) R * gmcRootSubunitReference R by
                     have hp  :=
                       Real.rpow_le_one (Real.exp_nonneg _) (by linarith)
                         (gmcRootAnnularExponent_pos (γ := γ) (q := ( p - 1  : ℝ)) hγ hq ( by linarith  :  p - 1  + 1 < 4 / γ ^ 2)).le
                     exact (regularizedGMC_inner_clipped_subunit_moment_bound (P := P) (X := X) (Xc := Xc) hX γ ( p - 1  : ℝ) hXc hq1 hR hRsmall u hq hcut hu).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by bound)) le_rfl)) hb)
               (show  ∫⁻ ω, (∑' n , gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω) γ R (Real.exp (-t)) u n) ^ ( p - 1  : ℝ) ∂P  ≤ gmcRootDyadicConstant γ ( p - 1  : ℝ) R * gmcRootSubunitReference R by
                     have hm n : AEMeasurable (fun ω =>
                         _ ^ ( p - 1  : ℝ)) P :=
                       ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
                         (measurable_regularizedGMC_clipped_dyadic_term (P := P) (X := X) (Xc := Xc) (R := R) (t := t) hX γ hXc u n).aemeasurable
                     exact LE.le.trans (by
                             apply lintegral_mono
                             intro ω
                             exact ennreal_rpow_tsum_le_tsum_rpow _ hq hq1) ((lintegral_tsum hm).trans_le (by
                         have h := ENNReal.tsum_le_tsum (show ∀ (n : ℕ),  ∫⁻ ω,  gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω) γ R (Real.exp (-t)) u n  ^ ( p - 1  : ℝ) ∂P  ≤ ENNReal.ofReal (R ^ (-γ ^ 2 * ( p - 1  : ℝ)) * (2 : ℝ) ^ (γ ^ 2 * ( p - 1  : ℝ))) * ENNReal.ofReal ((2 : ℝ) ^ (-( 2 * ( p - 1  : ℝ) + γ ^ 2 * ( p - 1  : ℝ) / 2 - γ ^ 2 * ( p - 1  : ℝ) ^ 2 / 2  - γ ^ 2 * ( p - 1  : ℝ)))) ^ n * (1 + gmcReferenceMeasure (Metric.ball 0 R)) by
                             intro n
                             by_cases ha : Real.exp (-t) ≤ gmcDyadicRadius R n
                             · have hn1 : 0 < gmcDyadicRadius R (n + 1) := by unfold gmcDyadicRadius; positivity
                               rw [show  ∫⁻ ω,  gmcClippedDyadicTerm _
                                   γ R _ u n  ^ ( p - 1  : ℝ) ∂P  =
                                   ENNReal.ofReal _ *
                                     gmcMassMoment P _ _ ( p - 1  : ℝ) by
                                   simp only [gmcClippedDyadicTerm, ite_eq_left ha, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
                                     ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hn1 _), ← Real.rpow_mul hn1.le]
                                   rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                                   rfl]
                               have h := mul_le_mul' (le_refl (ENNReal.ofReal ( gmcDyadicRadius R (n + 1)  ^ (-γ ^ 2 * ( p - 1  : ℝ)))))
                                 (regularizedGMC_local_subunit_ball_moment_scale_upper (P := P) (X := X) (Xc := Xc) (z := u) hX γ ( p - 1  : ℝ) hXc hq.le hq1 hR hRsmall (by unfold gmcDyadicRadius; positivity) (by
                                unfold gmcDyadicRadius
                                bound) ha hu)
                               rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), gmc_dyadic_weight_scale_eq_geometric (R := R) γ ( p - 1  : ℝ) hR n _,
                                 ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)] at h
                               assumption
                             simp [gmcClippedDyadicTerm, ite_eq_right ha, ENNReal.zero_rpow_of_pos hq])
                         rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at h
                         assumption))))).trans_eq (by unfold gmcRootClippedConstant; ring))
                    _ = _ := by simp))).trans (le_add_of_nonneg_right zero_le)
        · exact (regularizedGMC_coarse_chart_moment_upper       hX γ hXc p hp.le T hR.le Metric.isOpen_ball.measurableSet (fun x hx => (show ‖x‖ < R by simp_all).le) ht (by
              have he : Real.exp (-T) = R / 2 := by
                rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
              exact (neg_lt_neg_iff.mp (Real.exp_lt_exp.mp (by linarith))).le)).trans
              (le_add_of_nonneg_left zero_le)
      | succ n ih =>
        intro p hp hpn hcrit
        by_cases hsmall : p ≤ n + 2
        · grind
        · obtain ⟨C, hC, hRef⟩ := ih (p - 1) (by linarith) (by grind) (by linarith)
          grind [regularizedGMC_reference_moment_uniform_of_preceding_order]) n p hp (by linarith) hcrit

include hp

/-- The starting subunit range and higher-order induction together cover every positive
order in the literal sharp range, uniformly over all nonnegative cutoff parameters. -/
theorem regularizedGMC_reference_moment_uniform_nonnegative :
    ∃ C , C < ∞ ∧ ∀ t , 0 ≤ t →
      gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball 0 R) p ≤ C := by
  by_cases hp1 : p ≤ 1
  · refine ⟨gmcRootSubunitReference R, gmcRootSubunitReference_lt_top R, ?_⟩
    intro t ht
    exact regularizedGMC_subunit_moment_uniform hX γ p hXc hp hp1 _ t Metric.isOpen_ball.measurableSet
  grind [regularizedGMC_reference_positive_moment_uniform]

omit hXc

/-- All nonnegative limiting reference moments in the sharp range are finite, including the
subunit starting range and zero order. -/
theorem gmc_reference_nonnegative_moment_finite {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) :
    gmcMassMoment P M (Metric.ball 0 R) p < ∞ := by
  by_cases hp1 : p ≤ 1
  · let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
    exact (gmc_mass_subunit_moment_bound γ hX hM _ hp hp1).trans_lt (by simp)
  · let _ := hX.1
    obtain ⟨Xc, hXc, hlimit⟩ := hM.2
    obtain ⟨C, hC, hbound⟩ := regularizedGMC_reference_positive_moment_uniform hX hXc hγ hcrit hR hRsmall (lt_of_not_ge hp1)
    let f  :=  openBallApprox 0 R 
    let F : ℕ → Ω → ℝ := fun k ω => ∫ x, f k x ∂M ω
    have hcut (k n : ℕ)  := regularizedGMC_test_integral_aemeasurable hX hXc γ n Metric.isClosed_closedBall.measurableSet (by fun_prop) (by
                                                            intro x hx
                                                            have hxR : ‖x‖ ≤ R := by simp_all
                                                            linarith) (boundedContinuousFunction_eq_zero_off_tsupport_subset (openBallApprox_tsupport_subset 0 R k))
    have hconv (k : ℕ)  :=
      (hlimit (f k)).comp tendsto_natCast_atTop_atTop
    have hF (k : ℕ)  := (hconv k).aemeasurable (hcut k)
    have hFn (k : ℕ) (ω : Ω) : 0 ≤ F k ω :=
      integral_nonneg fun x => (openBallApproxFun_bounds ..).1
    have hfirst (k : ℕ) :  ∫⁻ ω, ENNReal.ofReal (F k ω) ^ p ∂P  ≤ C := by
      have hmeas (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal
          (max (∫ x, f k x ∂regularizedGMC P Xc γ n ω) 0) ^ p) P := by
        fun_prop
      have hb (n : ℕ) :  ∫⁻ ω, ENNReal.ofReal
          (max (∫ x, f k x ∂regularizedGMC P Xc γ n ω) 0) ^ p ∂P  ≤ C := by
        have hn :  ∫⁻ ω, ENNReal.ofReal
            (max (∫ x, f k x ∂regularizedGMC P Xc γ n ω) 0) ^ p ∂P  ≤
            gmcMassMoment P (regularizedGMC P Xc γ n) (Metric.ball 0 R) p := by
          apply lintegral_mono_ae
          filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hfin
          let _ := hfin
          rw [max_eq_left (integral_nonneg fun x => (openBallApproxFun_bounds ..).1)]
          exact ENNReal.rpow_le_rpow
            (gmc_ball_approx_ofReal_integral_le_mass ..) (by linarith)
        grind
      exact lintegral_ennreal_rpow_le_of_tendstoInMeasure C (hconv k) hmeas (ae_of_all P (hFn k)) hb
    let G (ω : Ω) := (M ω (Metric.ball 0 R)).toReal
    have hpow k : AEMeasurable (fun ω => ENNReal.ofReal (max (F k ω) 0) ^ p) P :=
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (by fun_prop)
    have hb k :  ∫⁻ ω, ENNReal.ofReal (max (F k ω) 0) ^ p ∂P  ≤ C := by
      simp_all
    have hf := lintegral_ennreal_rpow_le_of_tendstoInMeasure C (by
        apply tendstoInMeasure_of_tendsto_ae fun k => (hF k).aestronglyMeasurable
        filter_upwards with ω
        let _ := hM.1 ω
        exact openBallApprox_integral_tendsto ..) hpow (by simp) hb
    have he :  ∫⁻ ω, ENNReal.ofReal (G ω) ^ p ∂P  = gmcMassMoment P M (Metric.ball 0 R) p := by
      apply lintegral_congr
      intro ω
      let _ := hM.1 ω
      change ENNReal.ofReal  (M ω _).toReal  ^ p =
        ENNReal.rpow ..
      simp
    change  ∫⁻ ω, ENNReal.ofReal (G ω) ^ p ∂P  ≤ C at hf
    grind

end DOZZ.Proofs
