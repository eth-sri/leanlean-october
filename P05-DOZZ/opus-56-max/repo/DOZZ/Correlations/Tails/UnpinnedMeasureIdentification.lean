module

public import DOZZ.Correlations.Tails.IndependentProductLaw
public import DOZZ.GMC.FieldChaosConstantTrickConcave
import DOZZ.Correlations.Tails.OffCenterWickCopy
import DOZZ.Correlations.Tails.RandomScalarLimit
import DOZZ.Correlations.Tails.TransferredCompactTest
import DOZZ.Correlations.Tails.UnpinnedCutoffIdentity
import DOZZ.Correlations.Tails.UnpinnedDensity
import DOZZ.GMC.Annulus.PositiveRoot
import DOZZ.GMC.Assembly.CircleIntensity
public import DOZZ.Correlations.Tails.OffCenterCircleLaw
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.FourPoint.FourPointSExp

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DOZZ.Proofs

/-- Pin removal identifies the whole random measure on one common probability-one event.
Consequently the identity applies simultaneously to singular and random measurable integrands. -/
theorem unpinned_source_measure_identity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) {z : ℂ} (hz : 2 ≤ ‖z‖) {γ : ℝ} {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {N : Ω → Measure ℂ} (hN : IsAdmissibleGMCVersion P (Metric.ball 0 1) (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω (z+x) (Real.log (1/ε)) - Xc ω z 0) γ N) :
    ∀ᵐ ω ∂P, N ω = transferredMeasure (M ω) z γ (Xc ω z 0) := by
  obtain ⟨K, hKcompact, hKU, _, _, hKcofinal, f, hf, hdense⟩ :=
    exists_countable_dense_admissible_tests Metric.isOpen_ball
  filter_upwards [ae_all_iff.mpr (by
      intro nm
      obtain ⟨g, _, hg, he⟩ := (show ∃ g , HasCompactSupport g ∧ (∀ w, g w = (f nm) (w-z) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w))) ∧ (fun ω => ∫ x, (f nm) x ∂N ω) =ᵐ[P] fun ω => Real.exp (-γ * Xc ω z 0) * ∫ w, g w ∂M ω by
          have hfc := (hf nm.1 nm.2).1
          have hfU := (hf nm.1 nm.2).2.2
          obtain ⟨ρ, hρ, hf⟩ := compact_test_unit_margin hfc hfU
          obtain ⟨g, hgc, hg⟩ := transferred_compact_test z γ (f nm) hfc
          exact ⟨g, hgc, hg, by
              let  := hX.1
              have heps : Filter.Tendsto (fun n : ℕ => Real.exp _) Filter.atTop _ :=
                Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
              obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp
                (heps.eventually (gt_mem_nhds (show 0 < 1-ρ by linarith)))
              let t (n : ℕ) := ((L+n : ℕ) : ℝ)
              have ht : Filter.Tendsto t Filter.atTop Filter.atTop := by
                simpa only [Nat.add_comm, Function.comp_def] using tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat L)
              have hb n : ρ + Real.exp (-t n) ≤ 1 := by
                have h := hL _ (Nat.le_add_right L n)
                linarith
              have hA n : AEStronglyMeasurable ((fun n ω => ∫ w, g w ∂regularizedGMC P Xc γ (t n) ω) n) P :=
                (DOZZ.Assembly.regularizedGMC_integral_measurable hX hc γ _ g.continuous.measurable).aestronglyMeasurable
              have hEq n  := ae_of_all P fun ω =>
                                                                                     (show regularizedLogChaosTestMass P (Metric.ball 0 1) (fun x => normPlus x ^ (-4 : ℝ)) (fun ω ε x => Xc ω (z+x) (Real.log (1/ε)) - Xc ω z 0) γ ((t n) : ℝ) ω (f nm) = Real.exp (-γ * Xc ω z 0) * ∫ w, g w ∂regularizedGMC P Xc γ ((t n) : ℝ) ω by
                  rw [regularizedLogChaosTestMass, show logRegularizationReference _
                      _ = volume.restrict _ by
                      rw [logRegularizationReference_restrict_of_subset _ Metric.isOpen_ball.measurableSet (subset_univ _)]
                      simp only [logRegularizationReference, Measure.restrict_univ]
                      exact gmcReferenceMeasure_restrict_unit_chart Metric.isOpen_ball.measurableSet fun x hx => (by simp_all : ‖x‖ < 1).le, show Real.log _ = ((t n) : ℝ) by simp,
                    regularized_integral_volume hX hc γ ((t n) : ℝ) ω g, ← integral_add_left_eq_self (μ := volume)
                    _ z, ← integral_const_mul, integral_restrict_eq_integral_of_zero_on_compl volume Metric.isOpen_ball.measurableSet (by
                      intro x hx
                      have hf0 : (f nm) x = 0 := by
                        by_contra h
                        have hlt : ‖x‖ < 1 := by grind
                        simp_all
                      grind)]
                  apply integral_congr_ae
                  filter_upwards [] with x
                  rw [hg (z+x), add_sub_cancel_left]
                  by_cases hx : (f nm) x = 0
                  · grind
                  · let p : localCircle := ⟨(x,((t n) : ℝ)), by grind⟩
                    obtain ⟨hO, hU⟩ := local_circle_second_moments hX hc hz p
                    rw [hO, hU, show Real.exp (γ * (Xc ω (z + p.val.1) p.val.2 - Xc ω z 0) - γ ^ 2 / 2 * p.val.2) = Real.exp (-γ * Xc ω z 0) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus (z + p.val.1))) * (Real.exp (γ * Xc ω (z + p.val.1) p.val.2 - γ ^ 2 / 2 * (p.val.2 + 2 * Real.log ‖z + p.val.1‖)) * normPlus (z + p.val.1) ^ (-4 : ℝ)) by
                        rw [Real.rpow_def_of_pos (by unfold normPlus; positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
                          show normPlus (z + p.val.1) = ‖z + p.val.1‖ by
                            apply max_eq_right
                            have h := localCircle_exterior hz p
                            grind [Real.exp_pos]]
                        ring_nf]
                    ring).symm
              exact tendstoInMeasure_ae_unique ((hN.2.2.2 (f nm) hfc hfU).comp ht) ((tendstoInMeasure_mul_left hA (((hc.1 0).comp (measurable_id.prodMk measurable_const)).const_mul _).exp.aestronglyMeasurable ((DOZZ.Assembly.isGMCOf_tendstoInMeasure hX hc γ hM g).comp ht)).congr_left hEq)⟩)
      filter_upwards [he] with ω hω
      exact hω.trans (show (∫ x, (f nm) x ∂transferredMeasure (M ω) z γ (Xc ω z 0)) = Real.exp (-γ * (Xc ω z 0)) * ∫ w, g w ∂(M ω) by
          rw [transferredMeasure, integral_map (by fun_prop)
            (by fun_prop), integral_withDensity_eq_integral_toReal_smul (by
              unfold normPlus
              fun_prop)
            (by simp)]
          simp only [smul_eq_mul]
          rw [show (fun w  => (ENNReal.ofReal
              _).toReal * (f nm) _) =
              fun w => Real.exp _ * g w by
              funext w
              rw [ENNReal.toReal_ofReal (by positivity), hg w]
              ring, integral_const_mul]
          congr 1
          apply integral_restrict_eq_integral_of_zero_on_compl (M ω) Metric.isOpen_ball.measurableSet
          intro w hw
          rw [hg w]
          have hfw  := image_eq_zero_of_notMem_tsupport fun h => hw (by
           simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using  (hf nm.1 nm.2).2.2 h )
          grind).symm)] with ω hω
  let  := hM.1 ω
  let : IsFiniteMeasure (transferredMeasure (M ω) z γ (Xc ω z 0)) :=
    by
      let C  := ENNReal.ofReal
        (Real.exp (-γ * (Xc ω z 0)) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus z + 1)))
      let := isFiniteMeasure_withDensity (ne_top_of_le_ne_top
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (M ω) _)) (by
                simpa using  lintegral_mono_ae (μ := (M ω).restrict (Metric.ball z 1)) (g := fun _ => C) (by
                     filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
                     exact ENNReal.ofReal_le_ofReal ((show ∀ w ∈ Metric.ball z 1, Real.exp (-γ * (Xc ω z 0)) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w)) ≤ Real.exp (-γ * (Xc ω z 0)) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus z + 1)) by
                         intro w hw
                         have hwz : ‖w-z‖ < 1 := by grind [Metric.mem_ball, dist_eq_norm]
                         apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
                         apply Real.exp_le_exp.mpr
                         apply mul_le_mul_of_nonneg_left _ (by positivity)
                         exact Real.log_le_log (by unfold normPlus; positivity) (by
                             unfold normPlus
                             apply max_le
                             · norm_num
                             · have htri : ‖w‖ ≤ ‖w-z‖ + ‖z‖ := by
                                 simpa using norm_add_le (w-z) z
                               grind)) w hw)) ))
      change IsFiniteMeasure ((((M ω).restrict _).withDensity (fun w => ENNReal.ofReal
                                             (Real.exp (-γ * (Xc ω z 0)) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w))) : ℂ → ℝ≥0∞)).map _)
      infer_instance
  exact admissible_countable_tests_determine_chart_measures Metric.isOpen_ball (hN.2.1 ω) (by
      rw [transferredMeasure, Measure.map_apply (by fun_prop)
        (Metric.isOpen_ball  ).measurableSet.compl, show (fun w  => w-z) ⁻¹' (Metric.ball 0 1)ᶜ = (Metric.ball z 1)ᶜ by
          ext w
          simp [dist_eq_norm], withDensity_apply _ Metric.isOpen_ball.measurableSet.compl,
        Measure.restrict_restrict Metric.isOpen_ball.measurableSet.compl]
      simp) (fun L hL => hN.2.2.1 ω L hL) (fun L _ _ => measure_lt_top _ _) hKcompact hKU hKcofinal f (fun n m => ⟨(hf n m).1, (hf n m).2.1⟩) hdense fun n m => hω (n,m)

end DOZZ.Proofs
