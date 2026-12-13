/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.GFFStructure.PoissonEnergy
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Literal collar mass, radial probability laws and mixtures -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal Distributions BoundedContinuousFunction
namespace DOZZ.Proofs

private lemma integral_poissonCollarTest_mul_eq_mixture (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqs : tsupport q ⊆ Ioo 0 ε) (h : ℂ → ℝ) (hh : Measurable h)
    (hi : Integrable (fun w => poissonCollarTest c z ρ ε hρ hz q hq hqs w*h w)) :
    (∫ w, poissonCollarTest c z ρ ε hρ hz q hq hqs w*h w) =
      ∫ t, q t*(∫ v, unitPoissonWeight c ρ z v*h (c+(ρ+t) • v) ∂circleMeasure 0 0) := by
  let p := poissonCollarTest c z ρ ε hρ hz q hq hqs
  let F (w : ℂ) := p (c+w)*h (c+w)
  have hp := integrable_polarJacobian ((p.continuous.measurable.mul hh).comp (by fun_prop)) (hi.comp_add_left c)
  have ht : (volume : Measure (ℝ × ℝ)).restrict Complex.polarCoord.target =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [Complex.polarCoord_target, Measure.prod_restrict, Measure.volume_eq_prod]
  have hpol : (∫ w, p w*h w) = ∫ u in Ioi (0 : ℝ), q (u-ρ)*
      (∫ v, unitPoissonWeight c ρ z v*h (c+u • v) ∂circleMeasure 0 0) := by
    calc _ = ∫ w, F w := (integral_add_left_eq_self (fun w => p w*h w) c).symm
      _ = ∫ a in Complex.polarCoord.target, a.1*F (Complex.polarCoord.symm a) := by
          simpa only [smul_eq_mul, polarCoord_target, Complex.polarCoord_target] using
            (Complex.integral_comp_polarCoord_symm F).symm
      _ = ∫ u in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, u*F (Complex.polarCoord.symm (u,θ)) := by
          rw [ht] at hp ⊢; exact integral_prod _ hp
      _ = _ := integral_congr_ae <| (ae_restrict_mem measurableSet_Ioi).mono fun u hu => by
          have hpolar θ : Complex.polarCoord.symm (u,θ) = circleMap 0 u θ := by
            simp only [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]; push_cast; ring
          have hscale θ : circleMap 0 u θ = u • circleMap 0 1 θ := by
            simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.real_smul]
          calc _ = ∫ θ in Ioo (-Real.pi) Real.pi, (q (u-ρ)/(2*Real.pi))*
                (unitPoissonWeight c ρ z (circleMap 0 1 θ)*h (c+u • circleMap 0 1 θ)) :=
                setIntegral_congr_fun measurableSet_Ioo fun θ _ => by
                  dsimp only [F]
                  rw [hpolar, ← mul_assoc, poissonCollarTest_apply, hscale]
                  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
                  unfold poissonCollarValue unitPoissonWeight
                  rw [show c + u • Complex.exp (↑θ * Complex.I) = c + ↑u * Complex.exp (↑θ * Complex.I) by
                      simp [Complex.real_smul],
                    poissonBoundaryDirection_polar c ρ u θ hu,
                    norm_poissonPolarPoint_sub c u θ hu.le]
                  simp only [Complex.real_smul]; field_simp [(mem_Ioi.1 hu).ne']
            _ = (q (u-ρ)/(2*Real.pi))*(2*Real.pi*Real.circleAverage
                (fun v => unitPoissonWeight c ρ z v*h (c+u • v)) 0 1) := by
                rw [integral_const_mul, DOZZ.integral_circleAngle_eq_twoPi_mul_circleAverage
                  (fun v => unitPoissonWeight c ρ z v*h (c+u • v)) 1]
            _ = _ := by
                rw [integral_circleMeasure_eq_circleAverage 0 0
                  (fun v => unitPoissonWeight c ρ z v*h (c+u • v))
                  ((measurable_unitPoissonWeight c z ρ).mul (hh.comp (by fun_prop)))]
                simp only [neg_zero, Real.exp_zero]; field_simp
  rw [hpol, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa only [add_sub_cancel_left] using (integral_add_left_eq_self (μ := volume)
      (fun u : ℝ => q (u-ρ)*∫ v, unitPoissonWeight c ρ z v*h (c+u • v) ∂circleMeasure 0 0) ρ).symm
  · intro u hu
    have hq0 : q (u-ρ) = 0 := by
      by_contra hn
      have ht := hqs (subset_tsupport q (by simpa only [Function.mem_support] using hn))
      linarith [le_of_not_gt hu, ht.1]
    rw [hq0, zero_mul]

private lemma integrable_poissonCollarDensity (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    Integrable (poissonCollarDensity ε hε k) :=
  (poissonCollarDensity_contDiff ε hε k).continuous.integrable_of_hasCompactSupport
    (poissonCollarDensity_hasCompactSupport ε hε k)

/-- Actual smooth collars converge weakly to the normalized Poisson boundary functional. -/
theorem tendsto_integral_poissonCollarTest_mul_bounded (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (h : ℂ → ℝ) (hh : Continuous h)
    (M : ℝ) (hb : ∀ w, ‖h w‖ ≤ M) :
    Tendsto (fun k : ℕ => ∫ w, poissonCollarTest c z ρ (ε/((k : ℝ)+1)) hρ hz
      (poissonCollarDensity ε hε k) (poissonCollarDensity_contDiff ε hε k)
      (tsupport_poissonCollarDensity_subset ε hε k) w*h w)
      atTop (𝓝 (∫ v, unitPoissonWeight c ρ z v*h (c+ρ • v) ∂circleMeasure 0 0)) := by
  let A (r : ℝ) := ∫ v, unitPoissonWeight c ρ z v*h (c+r • v) ∂circleMeasure 0 0
  have hA : Continuous A := continuous_of_dominated
    (fun r => ((measurable_unitPoissonWeight c z ρ).mul (hh.measurable.comp (by fun_prop))).aestronglyMeasurable)
    (fun r => Eventually.of_forall fun v => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (unitPoissonWeight_nonneg c z v ρ hρ hz)]
      exact (mul_le_mul_of_nonneg_left (hb _) (unitPoissonWeight_nonneg c z v ρ hρ hz)).trans_eq (mul_comm _ _))
    ((integrable_unitPoissonWeight c z ρ hρ hz).const_mul M)
    (Eventually.of_forall fun v => continuous_const.mul (hh.comp (by fun_prop)))
  have he (k : ℕ) := integral_poissonCollarTest_mul_eq_mixture c z ρ (ε/((k : ℝ)+1)) hρ hz
    (poissonCollarDensity ε hε k) (poissonCollarDensity_contDiff ε hε k)
    (tsupport_poissonCollarDensity_subset ε hε k) h hh.measurable
    (((poissonCollarTest c z ρ (ε/((k : ℝ)+1)) hρ hz (poissonCollarDensity ε hε k)
      (poissonCollarDensity_contDiff ε hε k) (tsupport_poissonCollarDensity_subset ε hε k)).continuous.mul
        hh).integrable_of_hasCompactSupport
      (poissonCollarTest c z ρ (ε/((k : ℝ)+1)) hρ hz (poissonCollarDensity ε hε k)
        (poissonCollarDensity_contDiff ε hε k) (tsupport_poissonCollarDensity_subset ε hε k)).hasCompactSupport.mul_right)
  simp_rw [he]
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  obtain ⟨d, hd, hAd⟩ := Metric.continuousAt_iff.1 (hA.continuousAt (x := ρ)) (η/2) (half_pos hη)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_poissonCollarWidth ε).eventually (gt_mem_nhds hd))
  refine ⟨N, fun k hk => ?_⟩
  have hq := integrable_poissonCollarDensity ε hε k
  have hi : Integrable (fun t => poissonCollarDensity ε hε k t*A (ρ+t)) :=
    ((poissonCollarDensity_contDiff ε hε k).continuous.mul (hA.comp (by fun_prop))).integrable_of_hasCompactSupport
      (poissonCollarDensity_hasCompactSupport ε hε k).mul_right
  have hc : (∫ t, poissonCollarDensity ε hε k t*A ρ) = A ρ := by
    rw [integral_mul_const, integral_poissonCollarDensity, one_mul]
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hη)
  change |(∫ t, poissonCollarDensity ε hε k t * A (ρ + t)) - A ρ| ≤ η / 2
  rw [← hc, ← integral_sub hi (hq.mul_const (A ρ))]
  refine abs_integral_le_integral_abs.trans <| (integral_mono_ae (hi.sub (hq.mul_const (A ρ))).norm
    (hq.const_mul (η/2)) (ae_of_all _ fun t => ?_)).trans_eq
    (by rw [integral_const_mul, integral_poissonCollarDensity, mul_one])
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  by_cases ht : poissonCollarDensity ε hε k t = 0
  · simp [ht]
  · have hs := tsupport_poissonCollarDensity_subset ε hε k
      (subset_tsupport _ (by simpa only [Function.mem_support] using ht))
    have ha : |A (ρ+t)-A ρ| ≤ η/2 := by
      simpa only [Real.dist_eq] using (hAd (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs.1]; exact hs.2.trans (hN k hk))).le
    rw [← mul_sub, abs_mul, abs_of_nonneg (poissonCollarDensity_nonneg ε hε k t)]
    exact (mul_le_mul_of_nonneg_left ha (poissonCollarDensity_nonneg ε hε k t)).trans_eq (mul_comm _ _)

/-- The literal radial bump defines a probability measure on the collar displacement. -/
noncomputable def poissonCollarRadiusMeasure (ε : ℝ) (hε : 0 < ε) (k : ℕ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (poissonCollarDensity ε hε k t))

/-- The normalized radial collar measure is a probability measure. -/
theorem poissonCollarRadiusMeasure_isProbability (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    IsProbabilityMeasure (poissonCollarRadiusMeasure ε hε k) :=
  ⟨by rw [poissonCollarRadiusMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_poissonCollarDensity ε hε k)
      (ae_of_all _ (poissonCollarDensity_nonneg ε hε k)), integral_poissonCollarDensity, ENNReal.ofReal_one]⟩

/-- Two independent radial collar variables satisfy both literal support bounds. -/
theorem ae_poissonCollarRadiusMeasure_pair_mem (ε : ℝ) (hε : 0 < ε) (k l : ℕ) :
    ∀ᵐ t : ℝ × ℝ ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l),
      t ∈ Ioo 0 (ε/((k : ℝ)+1)) ×ˢ Ioo 0 (ε/((l : ℝ)+1)) := by
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := poissonCollarRadiusMeasure_isProbability ε hε l
  have h1 (m : ℕ) : ∀ᵐ t ∂poissonCollarRadiusMeasure ε hε m, t ∈ Ioo 0 (ε/((m : ℝ)+1)) := by
    rw [poissonCollarRadiusMeasure, ae_withDensity_iff
      (poissonCollarDensity_contDiff ε hε m).continuous.measurable.ennreal_ofReal]
    exact ae_of_all _ fun t ht => tsupport_poissonCollarDensity_subset ε hε m <|
      subset_tsupport _ fun hz => ht (by rw [hz, ENNReal.ofReal_zero])
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).2
    ((h1 k).mono fun _ ht => (h1 l).mono fun _ hs => ⟨ht, hs⟩)

/-- Radial product integration is the literal density tensor integral. -/
theorem integral_poissonCollarRadiusMeasure_pair (ε : ℝ) (hε : 0 < ε) (k l : ℕ)
    (A : ℝ × ℝ → ℝ) :
    (∫ t : ℝ × ℝ, A t
      ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)) =
      ∫ t : ℝ × ℝ, poissonCollarDensity ε hε k t.1*poissonCollarDensity ε hε l t.2*A t := by
  have hprod : (poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l) =
      (volume : Measure (ℝ × ℝ)).withDensity (fun t =>
        ENNReal.ofReal (poissonCollarDensity ε hε k t.1*poissonCollarDensity ε hε l t.2)) := by
    rw [poissonCollarRadiusMeasure, poissonCollarRadiusMeasure, prod_withDensity
      (poissonCollarDensity_contDiff ε hε k).continuous.measurable.ennreal_ofReal
      (poissonCollarDensity_contDiff ε hε l).continuous.measurable.ennreal_ofReal, Measure.volume_eq_prod]
    congr 1; funext t; exact (ENNReal.ofReal_mul (poissonCollarDensity_nonneg ε hε k t.1)).symm
  rw [hprod, integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_ofReal (mul_nonneg (poissonCollarDensity_nonneg ε hε k _)
      (poissonCollarDensity_nonneg ε hε l _)), smul_eq_mul]
  · exact (((poissonCollarDensity_contDiff ε hε k).continuous.measurable.comp measurable_fst).mul
      ((poissonCollarDensity_contDiff ε hε l).continuous.measurable.comp measurable_snd)).ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

/-- Integrating the absolute angular error against two independently shrinking bump laws
still tends to zero, uniformly once both indices are sufficiently large. -/
theorem eventually_poissonCollar_angularLog_error_le (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ k l : ℕ, N ≤ k → N ≤ l →
      |∫ t : ℝ × ℝ, poissonCollarDensity ε hε k t.1*poissonCollarDensity ε hε l t.2*
        (∫ p : ℂ × ℂ,
          |Real.log ‖(ρ+t.1) • p.1-(ρ+t.2) • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|
          ∂(circleMeasure 0 0).prod (circleMeasure 0 0))| ≤ η := by
  let A (t : ℝ × ℝ) := ∫ p : ℂ × ℂ,
    |Real.log ‖(ρ+t.1) • p.1-(ρ+t.2) • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|
    ∂(circleMeasure 0 0).prod (circleMeasure 0 0)
  have hshift : Tendsto (fun t : ℝ × ℝ => (ρ+t.1,ρ+t.2))
      (𝓝[Icc 0 ε ×ˢ Icc 0 ε] (0,0)) (𝓝[Icc ρ (ρ+ε) ×ˢ Icc ρ (ρ+ε)] (ρ,ρ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht =>
        ⟨⟨le_add_of_nonneg_right ht.1.1, add_le_add le_rfl ht.1.2⟩,
         ⟨le_add_of_nonneg_right ht.2.1, add_le_add le_rfl ht.2.2⟩⟩⟩
    simpa only [add_zero] using
      (by fun_prop : Continuous (fun t : ℝ × ℝ => (ρ+t.1,ρ+t.2))).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Icc 0 ε ×ˢ Icc 0 ε) (a := (0,0)))
  have hA : ContinuousWithinAt A (Icc 0 ε ×ˢ Icc 0 ε) (0,0) := by
    simpa only [ContinuousWithinAt, A, Function.comp_def, add_zero, sub_self, abs_zero, integral_zero] using
      (tendsto_radial_circleLog_error ρ (ρ+ε) hρ).comp hshift
  obtain ⟨d, hd, hAd⟩ := Metric.continuousWithinAt_iff.1 hA η hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_poissonCollarWidth ε).eventually (gt_mem_nhds hd))
  refine ⟨N, fun k l hk hl => ?_⟩
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := poissonCollarRadiusMeasure_isProbability ε hε l
  rw [← integral_poissonCollarRadiusMeasure_pair ε hε k l A]
  have hsmall : ∀ᵐ t ∂(poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l), ‖A t‖ ≤ η :=
    (ae_poissonCollarRadiusMeasure_pair_mem ε hε k l).mono fun t ht => by
      have hbd (m : ℕ) : ε/((m : ℝ)+1) ≤ ε := (div_le_iff₀ (by positivity)).2 (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      have htbox : t ∈ Icc 0 ε ×ˢ Icc 0 ε := ⟨⟨ht.1.1.le, ht.1.2.le.trans (hbd k)⟩, ⟨ht.2.1.le, ht.2.2.le.trans (hbd l)⟩⟩
      have hdist : dist t (0,0) < d := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos ht.1.1, abs_of_pos ht.2.1, max_lt_iff]
        exact ⟨ht.1.2.trans (hN k hk), ht.2.2.trans (hN l hl)⟩
      simpa only [A, add_zero, sub_self, abs_zero, integral_zero, dist_zero_right] using (hAd htbox hdist).le
  simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const hsmall

/-- Actual radial collar mixtures of the angular error are integrable, including their diagonal. -/
theorem integrable_poissonCollar_angularLog_error (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε)
    (k l : ℕ) :
    Integrable (fun t : ℝ × ℝ => ∫ p : ℂ × ℂ,
      |Real.log ‖(ρ+t.1) • p.1-(ρ+t.2) • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|
      ∂(circleMeasure 0 0).prod (circleMeasure 0 0))
      ((poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)) := by
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := poissonCollarRadiusMeasure_isProbability ε hε l
  let _ := circleMeasure_isProbability (0 : ℂ) 0
  have hm : StronglyMeasurable (fun a : (ℝ × ℝ) × (ℂ × ℂ) =>
      |Real.log ‖(ρ+a.1.1) • a.2.1-(ρ+a.1.2) • a.2.2‖-Real.log ‖ρ • a.2.1-ρ • a.2.2‖|) :=
    (by fun_prop : Measurable _).stronglyMeasurable
  refine (integrable_const (2*(|Real.log (2*(ρ+ε))|+|Real.log ρ|+
    ∫ p : ℂ × ℂ, |Real.log ‖p.1-p.2‖| ∂(circleMeasure 0 0).prod (circleMeasure 0 0)))).mono'
      hm.integral_prod_right'.aestronglyMeasurable
      ((ae_poissonCollarRadiusMeasure_pair_mem ε hε k l).mono fun t ht => ?_)
  have hbd (m : ℕ) : ε/((m : ℝ)+1) ≤ ε := (div_le_iff₀ (by positivity)).2 (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have hrB : ρ+t.1 ≤ ρ+ε := add_le_add le_rfl (ht.1.2.le.trans (hbd k))
  have hsB : ρ+t.2 ≤ ρ+ε := add_le_add le_rfl (ht.2.2.le.trans (hbd l))
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have habs : Integrable (fun p : ℂ × ℂ => |Real.log ‖p.1-p.2‖|) ((circleMeasure 0 0).prod (circleMeasure 0 0)) := by
    simpa only [Real.norm_eq_abs] using integrable_unitCircle_log_distance.norm
  have hmono : (∫ p : ℂ × ℂ, |Real.log ‖(ρ+t.1) • p.1-(ρ+t.2) • p.2‖-Real.log ‖ρ • p.1-ρ • p.2‖|
      ∂(circleMeasure 0 0).prod (circleMeasure 0 0)) ≤
      ∫ p : ℂ × ℂ, 2*(|Real.log (2*(ρ+ε))|+|Real.log ρ|+|Real.log ‖p.1-p.2‖|)
        ∂(circleMeasure 0 0).prod (circleMeasure 0 0) :=
    integral_mono_ae
      (integrable_radial_circleLog_error ρ (ρ+ε) (ρ+t.1) (ρ+t.2) hρ
        (le_add_of_nonneg_right ht.1.1.le) (le_add_of_nonneg_right ht.2.1.le) hrB hsB)
      (((integrable_const _).add habs).const_mul 2)
      (ae_unitCircle_pair_spec.mono fun p hp => (abs_sub _ _).trans <| by
        linarith [abs_log_norm_smul_sub_le p.1 p.2 hp.1 hp.2.1 hp.2.2 ρ (ρ+ε) (ρ+t.1) (ρ+t.2) hρ
            (le_add_of_nonneg_right ht.1.1.le) (le_add_of_nonneg_right ht.2.1.le) hrB hsB,
          abs_log_norm_smul_sub_le p.1 p.2 hp.1 hp.2.1 hp.2.2 ρ (ρ+ε) ρ ρ hρ le_rfl le_rfl
            (by linarith) (by linarith)])
  refine hmono.trans_eq ?_
  rw [integral_const_mul, integral_add (integrable_const _) habs]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- The canonical literal collar test with its normalized smooth bump. -/
noncomputable def canonicalPoissonCollarTest (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (k : ℕ) : TestFn :=
  poissonCollarTest c z ρ (ε/((k : ℝ)+1)) hρ hz
    (poissonCollarDensity ε hε k) (poissonCollarDensity_contDiff ε hε k)
    (tsupport_poissonCollarDensity_subset ε hε k)

/-- The canonical literal collar density is nonnegative. -/
theorem canonicalPoissonCollarTest_nonneg (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (k : ℕ) (w : ℂ) :
    0 ≤ canonicalPoissonCollarTest c z ρ ε hρ hε hz k w :=
  poissonCollarValue_nonneg c z ρ hρ hz (poissonCollarDensity ε hε k)
    (poissonCollarDensity_nonneg ε hε k) w

/-- Canonical collar tests have literal total mass one. -/
theorem integral_canonicalPoissonCollarTest (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (k : ℕ) :
    (∫ w, canonicalPoissonCollarTest c z ρ ε hρ hε hz k w) = 1 := by
  have hi : Integrable (canonicalPoissonCollarTest c z ρ ε hρ hε hz k) volume :=
    (canonicalPoissonCollarTest c z ρ ε hρ hε hz k).continuous.integrable_of_hasCompactSupport
      (canonicalPoissonCollarTest c z ρ ε hρ hε hz k).hasCompactSupport
  simpa only [canonicalPoissonCollarTest, mul_one, integral_unitPoissonWeight c z ρ hρ hz,
      integral_poissonCollarDensity ε hε k] using
    integral_poissonCollarTest_mul_eq_mixture c z ρ (ε/((k : ℝ)+1)) hρ hz
      (poissonCollarDensity ε hε k) (poissonCollarDensity_contDiff ε hε k)
      (tsupport_poissonCollarDensity_subset ε hε k) (fun _ => (1 : ℝ)) measurable_const
      (by simpa only [canonicalPoissonCollarTest, mul_one] using hi)

/-- The literal collar density as a planar probability law. -/
noncomputable def canonicalPoissonCollarMeasure (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (k : ℕ) : Measure ℂ :=
  volume.withDensity (fun w => ENNReal.ofReal (canonicalPoissonCollarTest c z ρ ε hρ hε hz k w))

/-- The unit-angle Poisson probability measure. -/
noncomputable def unitPoissonMeasure (c : ℂ) (ρ : ℝ) (z : ℂ) : Measure ℂ :=
  (circleMeasure 0 0).withDensity (fun u => ENNReal.ofReal (unitPoissonWeight c ρ z u))

/-- The angular Poisson law is a probability at every interior parameter. -/
theorem unitPoissonMeasure_isProbability (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) : IsProbabilityMeasure (unitPoissonMeasure c ρ z) :=
  ⟨by rw [unitPoissonMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_unitPoissonWeight c z ρ hρ hz)
      (ae_of_all _ (unitPoissonWeight_nonneg c z · ρ hρ hz)),
    integral_unitPoissonWeight c z ρ hρ hz, ENNReal.ofReal_one]⟩

/-- Unit-angle Poisson integration is the actual angular weighted integral. -/
theorem integral_unitPoissonMeasure (c z : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (f : ℂ → ℝ) :
    (∫ u, f u ∂unitPoissonMeasure c ρ z) =
      ∫ u, unitPoissonWeight c ρ z u*f u ∂circleMeasure 0 0 := by
  rw [unitPoissonMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_unitPoissonWeight c z ρ).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (unitPoissonWeight_nonneg c z _ ρ hρ hz), smul_eq_mul]

/-- The angular Poisson probability stays on the unit circle. -/
theorem ae_norm_unitPoissonMeasure (c z : ℂ) (ρ : ℝ) :
    ∀ᵐ u ∂unitPoissonMeasure c ρ z, ‖u‖ = 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le <|
    (ae_norm_sub_center_circleMeasure 0 0).mono fun _ hu => by
      simpa only [sub_zero, neg_zero, Real.exp_zero] using hu

/-- Product Poisson integration is actual integration of both boundary weights. -/
theorem integral_unitPoissonMeasure_pair (c z w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) (F : ℂ × ℂ → ℝ) :
    (∫ p : ℂ × ℂ, F p ∂(unitPoissonMeasure c ρ z).prod (unitPoissonMeasure c ρ w)) =
      ∫ p : ℂ × ℂ, unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2*F p
        ∂(circleMeasure 0 0).prod (circleMeasure 0 0) := by
  have hprod : (unitPoissonMeasure c ρ z).prod (unitPoissonMeasure c ρ w) =
      ((circleMeasure 0 0).prod (circleMeasure 0 0)).withDensity
        (fun p => ENNReal.ofReal (unitPoissonWeight c ρ z p.1*unitPoissonWeight c ρ w p.2)) := by
    rw [unitPoissonMeasure, unitPoissonMeasure, prod_withDensity
      (measurable_unitPoissonWeight c z ρ).ennreal_ofReal (measurable_unitPoissonWeight c w ρ).ennreal_ofReal]
    congr 1; funext p; exact (ENNReal.ofReal_mul (unitPoissonWeight_nonneg c z p.1 ρ hρ hz)).symm
  rw [hprod, integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_ofReal (mul_nonneg (unitPoissonWeight_nonneg c z _ ρ hρ hz)
      (unitPoissonWeight_nonneg c w _ ρ hρ hw)), smul_eq_mul]
  · exact (((measurable_unitPoissonWeight c z ρ).comp measurable_fst).mul
      ((measurable_unitPoissonWeight c w ρ).comp measurable_snd)).ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

private lemma canonicalPoissonCollarMeasure_eq_map (c z : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (k : ℕ) :
    canonicalPoissonCollarMeasure c z ρ ε hρ hε hz k =
      ((poissonCollarRadiusMeasure ε hε k).prod (unitPoissonMeasure c ρ z)).map
        (fun a : ℝ × ℂ => c+(ρ+a.1) • a.2) := by
  have : IsProbabilityMeasure (canonicalPoissonCollarMeasure c z ρ ε hρ hε hz k) :=
    ⟨by rw [canonicalPoissonCollarMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        ((canonicalPoissonCollarTest c z ρ ε hρ hε hz k).continuous.integrable_of_hasCompactSupport
          (canonicalPoissonCollarTest c z ρ ε hρ hε hz k).hasCompactSupport)
        (ae_of_all _ (canonicalPoissonCollarTest_nonneg c z ρ ε hρ hε hz k)),
      integral_canonicalPoissonCollarTest, ENNReal.ofReal_one]⟩
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := unitPoissonMeasure_isProbability c z ρ hρ hz
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hmap : Measurable (fun a : ℝ × ℂ => c+(ρ+a.1) • a.2) := by fun_prop
  have hi : Integrable (fun a : ℝ × ℂ => f (c+(ρ+a.1) • a.2))
      ((poissonCollarRadiusMeasure ε hε k).prod (unitPoissonMeasure c ρ z)) :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hmap).aestronglyMeasurable
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hint_c : (∫ w, f w ∂canonicalPoissonCollarMeasure c z ρ ε hρ hε hz k) =
      ∫ w, canonicalPoissonCollarTest c z ρ ε hρ hε hz k w*f w := by
    rw [canonicalPoissonCollarMeasure, integral_withDensity_eq_integral_toReal_smul
      (canonicalPoissonCollarTest c z ρ ε hρ hε hz k).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (canonicalPoissonCollarTest_nonneg c z ρ ε hρ hε hz k _), smul_eq_mul]
  have hint_r (A : ℝ → ℝ) : (∫ t, A t ∂poissonCollarRadiusMeasure ε hε k) =
      ∫ t, poissonCollarDensity ε hε k t*A t := by
    rw [poissonCollarRadiusMeasure, integral_withDensity_eq_integral_toReal_smul
      (poissonCollarDensity_contDiff ε hε k).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (poissonCollarDensity_nonneg ε hε k _), smul_eq_mul]
  rw [hint_c, integral_map_of_stronglyMeasurable hmap f.continuous.measurable.stronglyMeasurable,
    integral_prod _ hi, hint_r]
  have hpolar := integral_poissonCollarTest_mul_eq_mixture c z ρ (ε/((k : ℝ)+1)) hρ hz
    (poissonCollarDensity ε hε k) (poissonCollarDensity_contDiff ε hε k)
    (tsupport_poissonCollarDensity_subset ε hε k) f f.continuous.measurable
    (((canonicalPoissonCollarTest c z ρ ε hρ hε hz k).continuous.mul f.continuous).integrable_of_hasCompactSupport
      (canonicalPoissonCollarTest c z ρ ε hρ hε hz k).hasCompactSupport.mul_right)
  change (∫ w, poissonCollarTest c z ρ _ hρ hz _ _ _ w*f w) = _
  rw [hpolar]
  exact integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [integral_unitPoissonMeasure c z ρ hρ hz])

/-- The literal two-collar law is the mapped product of both radial laws and both angular laws. -/
theorem canonicalPoissonCollarMeasure_pair_eq_map (c z w : ℂ) (ρ ε : ℝ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hz : z ∈ ball c ρ) (hw : w ∈ ball c ρ) (k l : ℕ) :
    (canonicalPoissonCollarMeasure c z ρ ε hρ hε hz k).prod
      (canonicalPoissonCollarMeasure c w ρ ε hρ hε hw l) =
      (((poissonCollarRadiusMeasure ε hε k).prod (poissonCollarRadiusMeasure ε hε l)).prod
        ((unitPoissonMeasure c ρ z).prod (unitPoissonMeasure c ρ w))).map
          (fun a : (ℝ × ℝ) × (ℂ × ℂ) => (c+(ρ+a.1.1) • a.2.1,c+(ρ+a.1.2) • a.2.2)) := by
  let _ := poissonCollarRadiusMeasure_isProbability ε hε k
  let _ := poissonCollarRadiusMeasure_isProbability ε hε l
  let _ := unitPoissonMeasure_isProbability c z ρ hρ hz
  let _ := unitPoissonMeasure_isProbability c w ρ hρ hw
  have h1 : Measurable (fun a : ℝ × ℂ => c+(ρ+a.1) • a.2) := by fun_prop
  let μa := poissonCollarRadiusMeasure ε hε k; let μb := unitPoissonMeasure c ρ z
  let μc := poissonCollarRadiusMeasure ε hε l; let μd := unitPoissonMeasure c ρ w
  let swap : (ℝ × ℂ) × (ℝ × ℂ) ≃ᵐ (ℝ × ℝ) × (ℂ × ℂ) :=
    ⟨Equiv.prodProdProdComm ℝ ℂ ℝ ℂ, by change Measurable fun a : (ℝ × ℂ) × (ℝ × ℂ) => ((a.1.1,a.2.1),(a.1.2,a.2.2)); fun_prop,
      by change Measurable fun a : (ℝ × ℝ) × (ℂ × ℂ) => ((a.1.1,a.2.1),(a.1.2,a.2.2)); fun_prop⟩
  have hswap : MeasurePreserving swap ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) :=
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μa μc (μb.prod μd))).comp <|
      ((MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)).comp <|
        ((MeasurePreserving.id μa).prod ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))).comp <|
          ((MeasurePreserving.id μa).prod (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μb μc μd))).comp
            (measurePreserving_prodAssoc μa μb (μc.prod μd))
  rw [canonicalPoissonCollarMeasure_eq_map c z ρ ε hρ hε hz k,
    canonicalPoissonCollarMeasure_eq_map c w ρ ε hρ hε hw l, Measure.map_prod_map _ _ h1 h1,
    ← hswap.map_eq, Measure.map_map (by fun_prop) swap.measurable]
  rfl

end DOZZ.Proofs
