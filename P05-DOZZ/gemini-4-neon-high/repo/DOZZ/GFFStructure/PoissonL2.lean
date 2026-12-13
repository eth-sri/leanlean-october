/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.GFFStructure.PoissonMixture

/-!
# Actual Poisson collar L² limits in the given realization
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal Distributions
namespace DOZZ.Proofs

private lemma eventually_collar_cov_uniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε δ a : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hεδ : ε < δ) (hpin : ‖c‖ + ρ + δ ≤ R) (haρ : a < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l → ∀ z w : ℂ,
      ∀ (hz : ‖z - c‖ ≤ a) (hw : ‖w - c‖ ≤ a),
        |covariance (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
            (canonicalPoissonCollarTest c z ρ ε hρ hε (mem_ball_iff_norm.2 (hz.trans_lt haρ)) k))
          (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
            (canonicalPoissonCollarTest c w ρ ε hρ hε (mem_ball_iff_norm.2 (hw.trans_lt haρ)) l)) P -
          (Real.log R - (∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1 * unitPoissonWeight c ρ w p.2 *
            Real.log ‖ρ • p.1 - ρ • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0)))| < η := by
  let _ := hX.1
  set M := (ρ ^ 2 / (ρ - a) ^ 2) ^ 2
  have hM : 0 ≤ M := sq_nonneg _
  have hη' : 0 < η / (M + 1) := div_pos hη (by linarith)
  obtain ⟨N, hN⟩ := eventually_poissonCollar_angularLog_error_le ρ ε hρ hε (η / (M + 1)) hη'
  have hwidth (m : ℕ) : ε / ((m : ℝ) + 1) ≤ ε :=
    (div_le_iff₀ (by positivity)).2 (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have hcross (f : TestFn) (hf : tsupport f ⊆ ball (0 : ℂ) R) :
      circleCross 0 (-Real.log R) f = ∫ z, f z * Real.log (normPlus z) :=
    integral_congr_ae (ae_of_all _ fun z => by
      by_cases h0 : f z = 0
      · simp [h0]
      · have hn : ‖z‖ ≤ R := (mem_ball_zero_iff.mp (hf (subset_tsupport f (Function.mem_support.2 h0)))).le
        dsimp only; rw [integral_gffKernel_exterior_origin R hR, max_eq_left hn]; ring)
  refine ⟨N, fun k l hk hl z w hz hw => ?_⟩
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := poissonCollarRadiusMeasure_isProbability ε hε l
  have hzD := mem_ball_iff_norm.2 (hz.trans_lt haρ)
  have hwD := mem_ball_iff_norm.2 (hw.trans_lt haρ)
  let _ := unitPoissonMeasure_isProbability c z ρ hρ hzD
  let _ := unitPoissonMeasure_isProbability c w ρ hρ hwD
  set fk := canonicalPoissonCollarTest c z ρ ε hρ hε hzD k
  set gl := canonicalPoissonCollarTest c w ρ ε hρ hε hwD l
  have hfk_supp : tsupport fk ⊆ ball (0 : ℂ) R :=
    tsupport_poissonCollarTest_inside_pin c z ρ (ε / ((k : ℝ) + 1)) δ R hρ ((hwidth k).trans_lt hεδ) hpin hzD _ _ _
  have hgl_supp : tsupport gl ⊆ ball (0 : ℂ) R :=
    tsupport_poissonCollarTest_inside_pin c w ρ (ε / ((l : ℝ) + 1)) δ R hρ ((hwidth l).trans_lt hεδ) hpin hwD _ _ _
  have hcov : covariance (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω fk)
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω gl) P =
      Real.log R - (∫ p : ℂ × ℂ, fk p.1 * gl p.2 * Real.log ‖p.1 - p.2‖ ∂((volume : Measure ℂ).prod volume)) := by
    have hv : variance (fun ω => Xc ω 0 (-Real.log R)) P = Real.log R := by
      rw [← covariance_self (hc.2.1 0 (-Real.log R)).aemeasurable,
        circleAverage_covariance_self X Xc hX hc, circleSelfEnergy_exterior_origin R hR]
    rw [exteriorPinnedEvaluation_covariance_expansion X Xc hX hc R,
      covariance_comm (fun ω => X ω fk), circleAverage_test_covariance P X Xc hX hc, hcross fk hfk_supp,
      circleAverage_test_covariance P X Xc hX hc, hcross gl hgl_supp, hv,
      ← densityEnergy_testFn, densityEnergy_eq_raw fk.continuous gl.continuous fk.hasCompactSupport gl.hasCompactSupport,
      integral_canonicalPoissonCollarTest, integral_canonicalPoissonCollarTest, one_mul, one_mul]
    have hraw : rawDensityEnergy fk gl =
        -(∫ p : ℂ × ℂ, fk p.1 * gl p.2 * Real.log ‖p.1 - p.2‖ ∂((volume : Measure ℂ).prod volume)) := by
      unfold rawDensityEnergy; rw [Measure.volume_eq_prod, ← integral_neg]; congr 1; funext p; ring
    rw [hraw]; ring
  rw [hcov, show Real.log R - (∫ p : ℂ × ℂ, fk p.1 * gl p.2 * Real.log ‖p.1 - p.2‖ ∂((volume : Measure ℂ).prod volume)) -
      (Real.log R - (∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1 * unitPoissonWeight c ρ w p.2 *
        Real.log ‖ρ • p.1 - ρ • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0))) =
      -((∫ p : ℂ × ℂ, fk p.1 * gl p.2 * Real.log ‖p.1 - p.2‖ ∂((volume : Measure ℂ).prod volume)) -
        (∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1 * unitPoissonWeight c ρ w p.2 *
          Real.log ‖ρ • p.1 - ρ • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0))) by ring, abs_neg]
  have hprod_eq : (canonicalPoissonCollarMeasure c z ρ ε hρ hε hzD k).prod
      (canonicalPoissonCollarMeasure c w ρ ε hρ hε hwD l) =
      ((volume : Measure ℂ).prod volume).withDensity (fun p => ENNReal.ofReal (fk p.1 * gl p.2)) := by
    rw [canonicalPoissonCollarMeasure, canonicalPoissonCollarMeasure,
      prod_withDensity fk.continuous.measurable.ennreal_ofReal gl.continuous.measurable.ennreal_ofReal]
    congr 1; funext p; exact (ENNReal.ofReal_mul (canonicalPoissonCollarTest_nonneg c z ρ ε hρ hε hzD k p.1)).symm
  have hmeas_d : Measurable (fun p : ℂ × ℂ => ENNReal.ofReal (fk p.1 * gl p.2)) := by fun_prop
  have hlogInt : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
      ((canonicalPoissonCollarMeasure c z ρ ε hρ hε hzD k).prod
        (canonicalPoissonCollarMeasure c w ρ ε hρ hε hwD l)) := by
    rw [hprod_eq]
    refine (integrable_withDensity_iff_integrable_smul' hmeas_d (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2 ?_
    refine (DOZZ.integral_complexLogKernelPair_eq_vec fk gl fk.continuous gl.continuous
      fk.hasCompactSupport gl.hasCompactSupport).1.neg.congr (ae_of_all _ fun p => by
        simp only [Pi.neg_apply, mul_neg, neg_neg, smul_eq_mul]
        rw [ENNReal.toReal_ofReal (mul_nonneg
          (canonicalPoissonCollarTest_nonneg c z ρ ε hρ hε hzD k p.1)
          (canonicalPoissonCollarTest_nonneg c w ρ ε hρ hε hwD l p.2))])
  set ν := ((poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)).prod
    ((unitPoissonMeasure c ρ z).prod (unitPoissonMeasure c ρ w))
  let Φ (q : (ℝ × ℝ) × (ℂ × ℂ)) := (c + (ρ + q.1.1) • q.2.1, c + (ρ + q.1.2) • q.2.2)
  have hΦ : Measurable Φ := by fun_prop
  have hf_m : Measurable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) := by fun_prop
  have hcomp : Integrable (fun q => Real.log ‖(Φ q).1 - (Φ q).2‖) ν :=
    (integrable_map_measure hf_m.aestronglyMeasurable hΦ.aemeasurable).1 <| by
      rw [← canonicalPoissonCollarMeasure_pair_eq_map c z w ρ ε hρ hε hzD hwD k l]; exact hlogInt
  have hcomp' : Integrable (fun q : (ℝ × ℝ) × (ℂ × ℂ) => Real.log ‖(ρ + q.1.1) • q.2.1 - (ρ + q.1.2) • q.2.2‖) ν :=
    hcomp.congr (ae_of_all _ fun q => by dsimp only [Φ]; congr 2; abel)
  have hi : Integrable (fun t : ℝ × ℝ => ∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1 * unitPoissonWeight c ρ w p.2 *
      Real.log ‖(ρ + t.1) • p.1 - (ρ + t.2) • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0))
      ((poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)) :=
    hcomp'.integral_prod_left.congr (ae_of_all _ fun t => integral_unitPoissonMeasure_pair c z w ρ hρ hzD hwD _)
  have hmix : (∫ p : ℂ × ℂ, fk p.1 * gl p.2 * Real.log ‖p.1 - p.2‖ ∂((volume : Measure ℂ).prod volume)) =
      ∫ t : ℝ × ℝ, (∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1 * unitPoissonWeight c ρ w p.2 *
        Real.log ‖(ρ + t.1) • p.1 - (ρ + t.2) • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0))
        ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l) := by
    calc _ = ∫ p : ℂ × ℂ, Real.log ‖p.1 - p.2‖ ∂(canonicalPoissonCollarMeasure c z ρ ε hρ hε hzD k).prod
            (canonicalPoissonCollarMeasure c w ρ ε hρ hε hwD l) := by
          rw [hprod_eq, integral_withDensity_eq_integral_toReal_smul hmeas_d (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          exact integral_congr_ae (ae_of_all _ fun p => by
            dsimp only
            rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg
              (canonicalPoissonCollarTest_nonneg c z ρ ε hρ hε hzD k p.1)
              (canonicalPoissonCollarTest_nonneg c w ρ ε hρ hε hwD l p.2))])
      _ = ∫ q, Real.log ‖(Φ q).1 - (Φ q).2‖ ∂ν := by
          rw [canonicalPoissonCollarMeasure_pair_eq_map, integral_map_of_stronglyMeasurable hΦ hf_m.stronglyMeasurable]
      _ = ∫ t, ∫ p, Real.log ‖(ρ + t.1) • p.1 - (ρ + t.2) • p.2‖
            ∂(unitPoissonMeasure c ρ z).prod (unitPoissonMeasure c ρ w)
            ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l) := by
          rw [integral_prod _ hcomp]; congr 1; funext t; congr 1; funext p; dsimp only [Φ]; congr 2; abel
      _ = _ := integral_congr_ae (ae_of_all _ fun t => integral_unitPoissonMeasure_pair c z w ρ hρ hzD hwD _)
  have hconst : (∫ _t : ℝ × ℝ, (∫ p : ℂ × ℂ,
      unitPoissonWeight c ρ z p.1 * unitPoissonWeight c ρ w p.2 * Real.log ‖ρ • p.1 - ρ • p.2‖
        ∂(circleMeasure 0 0).prod (circleMeasure 0 0))
        ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)) =
      (∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1 * unitPoissonWeight c ρ w p.2 *
        Real.log ‖ρ • p.1 - ρ • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0)) := by
    simp only [integral_const, probReal_univ, one_smul]
  have habs_le : |(∫ p : ℂ × ℂ, fk p.1 * gl p.2 * Real.log ‖p.1 - p.2‖ ∂((volume : Measure ℂ).prod volume)) -
      (∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1 * unitPoissonWeight c ρ w p.2 *
        Real.log ‖ρ • p.1 - ρ • p.2‖ ∂(circleMeasure 0 0).prod (circleMeasure 0 0))| ≤
      M * (∫ t : ℝ × ℝ, (∫ p : ℂ × ℂ,
        |Real.log ‖(ρ + t.1) • p.1 - (ρ + t.2) • p.2‖ - Real.log ‖ρ • p.1 - ρ • p.2‖|
        ∂(circleMeasure 0 0).prod (circleMeasure 0 0))
        ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)) := by
    rw [hmix, ← hconst, ← integral_sub hi (integrable_const _), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans <|
      integral_mono_ae (hi.sub (integrable_const _)).norm
        ((integrable_poissonCollar_angularLog_error ρ ε hρ hε k l).const_mul M) ?_
    filter_upwards [ae_poissonCollarRadiusMeasure_pair_mem ε hε k l] with t ht
    exact abs_poisson_radial_circleLog_sub_le c z w ρ a (ρ + ε) (ρ + t.1) (ρ + t.2) hρ haρ hz hw
      (le_add_of_nonneg_right ht.1.1.le) (le_add_of_nonneg_right ht.2.1.le)
      (add_le_add le_rfl (ht.1.2.le.trans (hwidth k))) (add_le_add le_rfl (ht.2.2.le.trans (hwidth l)))
  have hsmall : (∫ t : ℝ × ℝ, (∫ p : ℂ × ℂ,
      |Real.log ‖(ρ + t.1) • p.1 - (ρ + t.2) • p.2‖ - Real.log ‖ρ • p.1 - ρ • p.2‖|
      ∂(circleMeasure 0 0).prod (circleMeasure 0 0))
      ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)) ≤ η / (M + 1) :=
    (le_abs_self _).trans (by rw [integral_poissonCollarRadiusMeasure_pair]; exact hN k l hk hl)
  refine habs_le.trans_lt ((mul_le_mul_of_nonneg_left hsmall hM).trans_lt ?_)
  rw [show M * (η / (M + 1)) = η - η / (M + 1) by field_simp; ring]
  exact sub_lt_self η hη'

/-- Exterior-pinned test evaluations remain centered in the original probability space. -/
theorem exteriorPinnedEvaluation_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) (f : TestFn) :
    (∫ ω, exteriorPinnedEvaluation X Xc R hR ω f ∂P) = 0 := by
  let _ := hX.1
  unfold exteriorPinnedEvaluation
  rw [integral_sub ((equatorGFF_test_memLp X hX f).integrable (by norm_num))
    (((hc.2.1 0 (-Real.log R)).mul_const (∫ z : ℂ, f z)).integrable (by norm_num)), integral_mul_const,
    equatorGFF_test_integral X hX f, (circleAverage_isGaussianProcess P X Xc hX hc).2, zero_mul, sub_self]

/-- The genuine exterior-pinned test coordinate as an element of the original L² space. -/
noncomputable def exteriorPinnedTestL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) (f : TestFn) : Lp ℝ 2 P :=
  (exteriorPinnedEvaluation_memLp X Xc hX hc R hR f).toLp
    (fun ω => exteriorPinnedEvaluation X Xc R hR ω f)

/-- The L² representative agrees almost surely with the literal test evaluation. -/
theorem exteriorPinnedTestL2_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) (f : TestFn) :
    exteriorPinnedTestL2 P X Xc hX hc R hR f =ᵐ[P]
      fun ω => exteriorPinnedEvaluation X Xc R hR ω f := MemLp.coeFn_toLp _

/-- Exterior pinning is a linear operation on the jointly Gaussian original test/circle family. -/
theorem exteriorPinnedEvaluation_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) :
    IsGaussianProcess (fun f : TestFn => fun ω => exteriorPinnedEvaluation X Xc R hR ω f) P := by
  classical
  refine (circleAverage_tests_isGaussianProcess X Xc hX hc).of_isGaussianProcess fun f => ?_
  let pin : (ℂ × ℝ) ⊕ TestFn := Sum.inl (0, -Real.log R)
  let test : (ℂ × ℝ) ⊕ TestFn := Sum.inr f
  let I : Finset ((ℂ × ℝ) ⊕ TestFn) := {test, pin}
  refine ⟨I, (ContinuousLinearMap.proj (⟨test, by simp [I]⟩ : I) : (I → ℝ) →L[ℝ] ℝ) -
      (∫ z : ℂ, f z) • ContinuousLinearMap.proj ⟨pin, by simp [I]⟩, fun ω => ?_⟩
  simp only [exteriorPinnedEvaluation, sub_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Finset.restrict_def, test, pin, Sum.elim_inr, Sum.elim_inl, smul_eq_mul, mul_comm]

/-- The literal collar limits form an actual jointly Gaussian Poisson family in the given
probability space, with measurable centered coordinates and the exact raw L² limit. -/
theorem exists_exteriorPinned_poisson_gaussian_family
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε δ : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hεδ : ε < δ) (hpin : ‖c‖ + ρ + δ ≤ R) :
    ∃ H : {z : ℂ // z ∈ ball c ρ} → Ω → ℝ, IsGaussianProcess H P ∧
      ∀ z, Measurable (H z) ∧ MemLp (H z) 2 P ∧ (∫ ω, H z ω ∂P) = 0 ∧
        Tendsto (fun k => eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
          (canonicalPoissonCollarTest c z.1 ρ ε hρ hε z.2 k) - H z ω) 2 P) atTop (𝓝 0) := by
  let _ := hX.1
  have hR0 : 0 < R := by linarith
  have hnorm_sq (f g : TestFn) :
      ‖exteriorPinnedTestL2 P X Xc hX hc R hR0 f - exteriorPinnedTestL2 P X Xc hX hc R hR0 g‖ ^ 2 =
        variance (fun ω => exteriorPinnedEvaluation X Xc R hR0 ω f -
          exteriorPinnedEvaluation X Xc R hR0 ω g) P := by
    set D := exteriorPinnedTestL2 P X Xc hX hc R hR0 f - exteriorPinnedTestL2 P X Xc hX hc R hR0 g
    have hae : D =ᵐ[P] fun ω => exteriorPinnedEvaluation X Xc R hR0 ω f -
        exteriorPinnedEvaluation X Xc R hR0 ω g := by
      filter_upwards [Lp.coeFn_sub (exteriorPinnedTestL2 P X Xc hX hc R hR0 f)
        (exteriorPinnedTestL2 P X Xc hX hc R hR0 g),
        exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR0 f,
        exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR0 g] with ω hD hf hg
      rw [hD, Pi.sub_apply, hf, hg]
    have hm : MemLp (fun ω => exteriorPinnedEvaluation X Xc R hR0 ω f -
        exteriorPinnedEvaluation X Xc R hR0 ω g) 2 P :=
      (exteriorPinnedEvaluation_memLp X Xc hX hc R hR0 f).sub (exteriorPinnedEvaluation_memLp X Xc hX hc R hR0 g)
    have hmean : (∫ ω, D ω ∂P) = 0 := by
      rw [integral_congr_ae hae, integral_sub
        ((exteriorPinnedEvaluation_memLp X Xc hX hc R hR0 f).integrable (by norm_num))
        ((exteriorPinnedEvaluation_memLp X Xc hX hc R hR0 g).integrable (by norm_num)),
        exteriorPinnedEvaluation_integral_zero P X Xc hX hc, exteriorPinnedEvaluation_integral_zero P X Xc hX hc, sub_self]
    have hcov := covariance_L2_eq D D
    rw [hmean, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at hcov
    rw [← covariance_self hm.aemeasurable, ← covariance_congr_ae hae hae, hcov]
  have hex (z : {z : ℂ // z ∈ ball c ρ}) :
      ∃ H : Ω → ℝ, Measurable H ∧ MemLp H 2 P ∧ (∫ ω, H ω ∂P) = 0 ∧
        Tendsto (fun k => eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R hR0 ω
          (canonicalPoissonCollarTest c z.1 ρ ε hρ hε z.2 k) - H ω) 2 P) atTop (𝓝 0) := by
    have hz' : ‖z.1 - c‖ < ρ := mem_ball_iff_norm.1 z.2
    set a := (‖z.1 - c‖ + ρ) / 2
    have hC : CauchySeq (fun k => exteriorPinnedTestL2 P X Xc hX hc R hR0
        (canonicalPoissonCollarTest c z.1 ρ ε hρ hε z.2 k)) := Metric.cauchySeq_iff.2 fun η hη => by
      obtain ⟨N, hN⟩ := eventually_collar_cov_uniform P X Xc hX hc c R ρ ε δ a hR hρ hε hεδ hpin
        (by dsimp [a]; linarith) (η ^ 2 / 8) (by positivity)
      refine ⟨N, fun k hk l hl => ?_⟩
      let F (m : ℕ) := fun ω => exteriorPinnedEvaluation X Xc R hR0 ω
        (canonicalPoissonCollarTest c z.1 ρ ε hρ hε z.2 m)
      have hkL : MemLp (F k) 2 P := exteriorPinnedEvaluation_memLp X Xc hX hc R hR0 _
      have hlL : MemLp (F l) 2 P := exteriorPinnedEvaluation_memLp X Xc hX hc R hR0 _
      have hza : ‖z.1 - c‖ ≤ a := by dsimp [a]; linarith
      have hkk := abs_lt.1 (hN k k hk hk z.1 z.1 hza hza)
      have hll := abs_lt.1 (hN l l hl hl z.1 z.1 hza hza)
      have hkl := abs_lt.1 (hN k l hk hl z.1 z.1 hza hza)
      have hvar : variance (fun ω => F k ω - F l ω) P ≤ η ^ 2 / 2 := by
        change variance (F k - F l) P ≤ η ^ 2 / 2
        rw [← covariance_self (hkL.sub hlL).aemeasurable,
          covariance_sub_left hkL hlL (hkL.sub hlL), covariance_sub_right hkL hkL hlL,
          covariance_sub_right hlL hkL hlL, covariance_comm (F l) (F k)]
        dsimp only [F] at hkk hll hkl ⊢; linarith
      rw [dist_eq_norm]
      have he := hnorm_sq (canonicalPoissonCollarTest c z.1 ρ ε hρ hε z.2 k)
        (canonicalPoissonCollarTest c z.1 ρ ε hρ hε z.2 l)
      exact lt_of_pow_lt_pow_left₀ 2 hη.le (by rw [he]; linarith [sq_pos_of_pos hη])
    obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hC
    set f := (Lp.memLp H).aestronglyMeasurable.mk (fun ω => H ω)
    have heq : (fun ω => H ω) =ᵐ[P] f := (Lp.memLp H).aestronglyMeasurable.ae_eq_mk
    have hfL : MemLp f 2 P := MemLp.ae_eq heq (Lp.memLp H)
    have hto : hfL.toLp f = H := Lp.ext (hfL.coeFn_toLp.trans heq.symm)
    let Z (k : ℕ) := fun ω => exteriorPinnedEvaluation X Xc R hR0 ω
      (canonicalPoissonCollarTest c z.1 ρ ε hρ hε z.2 k)
    have hZ (k : ℕ) : MemLp (Z k) 2 P := exteriorPinnedEvaluation_memLp X Xc hX hc R hR0 _
    have hraw : Tendsto (fun k => eLpNorm (fun ω => Z k ω - f ω) 2 P) atTop (𝓝 0) := by
      refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Z hZ f hfL).1 ?_
      rw [hto]
      refine hH.congr fun k => Lp.ext ?_
      exact (exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR0 _).trans (hZ k).coeFn_toLp.symm
    exact ⟨f, (Lp.memLp H).aestronglyMeasurable.measurable_mk, hfL, by
      have hm := tendsto_integral_of_eLpNorm_sub hZ hfL hraw
      rw [show (fun k => ∫ ω, Z k ω ∂P) = fun _ => (0 : ℝ) from funext fun k =>
        exteriorPinnedEvaluation_integral_zero P X Xc hX hc R hR0 _] at hm
      exact tendsto_nhds_unique hm tendsto_const_nhds, hraw⟩
  choose H hmeas hmem hmean hlim using hex
  have hZ : ∀ k, IsGaussianProcess (fun z : {z : ℂ // z ∈ ball c ρ} => fun ω =>
      exteriorPinnedEvaluation X Xc R hR0 ω (canonicalPoissonCollarTest c z.1 ρ ε hρ hε z.2 k)) P := fun k =>
    (exteriorPinnedEvaluation_isGaussianProcess P X Xc hX hc R hR0).comp_right
      (fun z : {z : ℂ // z ∈ ball c ρ} => canonicalPoissonCollarTest c z.1 ρ ε hρ hε z.2 k)
  have hG : IsGaussianProcess H P := isGaussianProcess_of_eLpNorm_sub _ H hZ hmem hlim
  exact ⟨H, hG, fun z => ⟨hmeas z, hmem z, hmean z, hlim z⟩⟩

/-- Every raw Poisson collar limit has the genuine double-boundary covariance. -/
theorem exteriorPinned_poisson_rawLimit_covariance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c z w : ℂ) (R ρ ε δ : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hεδ : ε < δ) (hpin : ‖c‖ + ρ + δ ≤ R) (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ)
    (H J : Ω → ℝ) (hH : MemLp H 2 P) (hJ : MemLp J 2 P)
    (hHl : Tendsto (fun k => eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
      (canonicalPoissonCollarTest c z ρ ε hρ hε hz k) - H ω) 2 P) atTop (𝓝 0))
    (hJl : Tendsto (fun k => eLpNorm (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
      (canonicalPoissonCollarTest c w ρ ε hρ hε hw k) - J ω) 2 P) atTop (𝓝 0)) :
    covariance H J P = Real.log R - (∫ p : ℂ × ℂ,
      unitPoissonWeight c ρ z p.1 * unitPoissonWeight c ρ w p.2 * Real.log ‖ρ • p.1 - ρ • p.2‖
      ∂(circleMeasure 0 0).prod (circleMeasure 0 0)) := by
  let _ := hX.1
  have hcov := tendsto_covariance_of_eLpNorm_sub
    (fun k => exteriorPinnedEvaluation_memLp X Xc hX hc R _ (canonicalPoissonCollarTest c z ρ ε hρ hε hz k))
    (fun k => exteriorPinnedEvaluation_memLp X Xc hX hc R _ (canonicalPoissonCollarTest c w ρ ε hρ hε hw k))
    hH hJ hHl hJl
  have hzw : max ‖z - c‖ ‖w - c‖ < ρ := max_lt (mem_ball_iff_norm.1 hz) (mem_ball_iff_norm.1 hw)
  set a := (max ‖z - c‖ ‖w - c‖ + ρ) / 2
  refine tendsto_nhds_unique hcov <| Metric.tendsto_atTop.2 fun η hη => ?_
  obtain ⟨N, hN⟩ := eventually_collar_cov_uniform P X Xc hX hc c R ρ ε δ a hR hρ hε hεδ hpin
    (by dsimp [a]; linarith) η hη
  exact ⟨N, fun k hk => by
    rw [Real.dist_eq]
    exact hN k k hk hk z w (by dsimp [a]; linarith [le_max_left ‖z - c‖ ‖w - c‖])
      (by dsimp [a]; linarith [le_max_right ‖z - c‖ ‖w - c‖])⟩

end DOZZ.Proofs
