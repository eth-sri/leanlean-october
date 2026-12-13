module

public import NearlyMinimax.PairWindowModel
public import NearlyMinimax.StabilizedRatioRisk
public import NearlyMinimax.LowSmoothnessGridChoice
public import NearlyMinimax.PaperGoals

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem elementary_minimax_rms_low_smoothness_upper {d : ℕ} (C : ModelConstants d)
    (hs : C.smoothness ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      minimaxRMS C n ≤ ENNReal.ofReal (A * lowSmoothnessScale C.smoothness d n) := by
  let Rrow := responseFourthBound C + (C.varianceUpper + responseSecondBound C) ^ 2
  let Rker := 8 * responseFourthBound C + 2 * C.varianceUpper ^ 2
  let Rbias := (2 * ((d : ℝ) + 1) * C.holderBound) ^ 4 * (Real.sqrt d) ^ (4 * elementarySmoothness C)
  let K := (64 * C.densityUpper ^ 2 * Rrow + 32 * C.densityUpper ^ 2 * C.varianceUpper ^ 2) +
    (16 * C.densityUpper * (Rker + C.varianceUpper ^ 2)) + (2 * C.densityUpper ^ 2 * Rbias)
  have hU : 0 < C.densityUpper := zero_lt_one.trans C.one_lt_densityUpper
  have hRrow : 0 < Rrow := add_pos_of_pos_of_nonneg (responseFourthBound_pos C) (sq_nonneg _)
  have hRker : 0 < Rker := by have := responseFourthBound_pos C; dsimp [Rker]; positivity
  have hRbias : 0 ≤ Rbias := by dsimp [Rbias]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  let A := 2 * Real.sqrt (K * (2 * (5 : ℝ) ^ d + 1)) + (C.varianceUpper - C.varianceLower)
  have hdiam : 0 < C.varianceUpper - C.varianceLower := sub_pos.mpr C.variance_interval
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, fun n hn => ?_⟩
  have hsm : elementarySmoothness C = C.smoothness := min_eq_left hs
  have he : -4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness) = -(4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)) := by ring
  by_cases hn2 : 2 ≤ n
  · let k := lowSmoothnessGrid d (elementarySmoothness C) n
    have hk : 0 < k := by
      have := lowSmoothnessGrid_ge_four (d := d) (elementarySmoothness_pos C) (by exact_mod_cast hn : 1 ≤ (n : ℝ))
      dsimp [k]; omega
    let numK : Observation d × Observation d → ℝ := pairWindowScore (regularObservationLabel k hk) Prod.snd 0
    let denK : Observation d × Observation d → ℝ := sameLabelKernel (regularObservationLabel k hk)
    let num := PairUStatistic.pairAverage n numK
    let den := PairUStatistic.pairAverage n denK
    let fl := 1 / (2 * (k : ℝ) ^ d)
    have hmN : Measurable num := PairUStatistic.pairAverage_measurable n
      (pairWindowScore_measurable _ (regularObservationLabel_measurable k hk) Prod.snd measurable_snd 0)
    have hmD : Measurable den := PairUStatistic.pairAverage_measurable n
      (sameLabelKernel_measurable _ (regularObservationLabel_measurable k hk))
    let est : Estimator d n := ⟨stabilizedRatio C.varianceLower C.varianceUpper fl num den,
      stabilizedRatio_measurable _ _ _ hmN hmD⟩
    have hM0 : 0 ≤ K * (1 / (n : ℝ) + (k : ℝ) ^ d / ((n : ℝ) * ((n : ℝ) - 1)) + (k : ℝ) ^ (-4 * elementarySmoothness C)) := by
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have : 0 < (n : ℝ) - 1 := by linarith
      positivity
    have hwcr : worstCaseRisk C est ≤
        ENNReal.ofReal (K * (1 / (n : ℝ) + (k : ℝ) ^ d / ((n : ℝ) * ((n : ℝ) - 1)) + (k : ℝ) ^ (-4 * elementarySmoothness C))) := by
      refine iSup_le fun ⟨θ, hθ⟩ => ?_
      haveI := observationLaw_isProbability C θ hθ
      haveI := sampleLaw_isProbability C θ hθ n
      have hi := iIndepFun_pi (μ := fun _ : Fin n => observationLaw θ) (X := fun _ => id) fun _ => aemeasurable_id
      have hp := fun i => measurePreserving_eval (fun _ : Fin n => observationLaw θ) i
      have hT : Integrable (fun z => (est.val z - θ.variance) ^ 2) (sampleLaw θ n) :=
        (stabilizedRatio_error_memLp (sampleLaw θ n) (a := fl) hmN hmD hθ.2.2.2.2.2.1 hθ.2.2.2.2.2.2.1).integrable_sq
      rw [meanSquaredRisk, ← ofReal_integral_eq_lintegral_ofReal hT (Eventually.of_forall fun _ => sq_nonneg _)]
      apply ENNReal.ofReal_mono
      have hsc_eq (z : Fin n → Observation d) : num z - θ.variance * den z = PairUStatistic.pairAverage n (regularPairScore θ k hk) z := by
        have hke : regularPairScore θ k hk = fun p => numK p - θ.variance * denK p := funext fun p => by
          unfold regularPairScore numK denK pairWindowScore sameLabelKernel; split_ifs <;> ring
        rw [hke]; dsimp only [num, den]; unfold PairUStatistic.pairAverage; simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      have hS2 : MemLp (fun z => num z - θ.variance * den z) 2 (sampleLaw θ n) := by
        simp_rw [hsc_eq]; exact PairUStatistic.pairAverage_memLp_two (fun i (z : Fin n → Observation d) => z i) hi hp (regularPairScore_memLp C θ hθ k hk)
      have hD2 : MemLp den 2 (sampleLaw θ n) :=
        PairUStatistic.pairAverage_memLp_two (fun i (z : Fin n → Observation d) => z i) hi hp
          (sameLabelKernel_memLp (observationLaw θ) _ (regularObservationLabel_measurable k hk))
      have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1 : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hV0 : 0 ≤ θ.variance := C.varianceLower_pos.le.trans hθ.2.2.2.2.2.1
      have hVU : θ.variance ≤ C.varianceUpper := hθ.2.2.2.2.2.2.1
      have hfl : 0 < fl := by dsimp [fl]; positivity
      have hED : 2 * fl ≤ regularGridCollisionMass θ k hk := by
        convert regularGridCollisionMass_lower C θ hθ k hk using 1; dsimp [fl]; field_simp
      have hM := stabilized_ratio_mse_le (sampleLaw θ n) hmN hmD hS2 hD2 hfl hθ.2.2.2.2.2.1 hVU hV0 hED
      have hDfluct : (∫ z, (den z - regularGridCollisionMass θ k hk) ^ 2 ∂sampleLaw θ n) ≤
          4 / (n : ℝ) * (C.densityUpper / (k : ℝ) ^ d) ^ 2 + 2 / ((n : ℝ) * (n - 1 : ℕ)) * (C.densityUpper / (k : ℝ) ^ d) := by
        have h1 := PairUStatistic.pairAverage_centered_sq_le hn2 (fun i (z : Fin n → Observation d) => z i) hi hp
          (sameLabelKernel_measurable _ (regularObservationLabel_measurable k hk))
          (sameLabelKernel_memLp (observationLaw θ) _ (regularObservationLabel_measurable k hk))
          (fun x y => (sameLabelKernel_symmetric _ (regularObservationLabel_measurable k hk) (x, y)).symm)
        change (∫ z, (den z - ∫ p, denK p ∂(observationLaw θ).prod (observationLaw θ)) ^ 2 ∂sampleLaw θ n) ≤ _ at h1
        rw [sameLabelKernel_integral (observationLaw θ) _ (regularObservationLabel_measurable k hk)] at h1
        simp only [PairUStatistic.rowIntegral] at h1
        rw [sameLabelKernel_row_square_integral (observationLaw θ) _ (regularObservationLabel_measurable k hk),
          sameLabelKernel_square_integral (observationLaw θ) _ (regularObservationLabel_measurable k hk)] at h1
        simp only [regularObservationLabel_mass C θ hθ k hk] at h1
        exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (regularGridCollisionRowEnergy_upper C θ hθ k hk) (by positivity))
          (mul_le_mul_of_nonneg_left (regularGridCollisionMass_upper C θ hθ k hk) (by positivity)))
      have hS2m : (∫ z, (num z - θ.variance * den z) ^ 2 ∂sampleLaw θ n) ≤
          8 / (n : ℝ) * (C.densityUpper / (k : ℝ) ^ d) ^ 2 * Rrow +
          2 / ((n : ℝ) * (n - 1 : ℕ)) * Rker * (C.densityUpper / (k : ℝ) ^ d) +
          ((regularGridOscillation C k ^ 2 / 2) * (C.densityUpper / (k : ℝ) ^ d)) ^ 2 := by
        let b := ∫ p, regularPairScore θ k hk p ∂(observationLaw θ).prod (observationLaw θ)
        have hS' := PairUStatistic.pairAverage_memLp_two (fun i (z : Fin n → Observation d) => z i) hi hp (regularPairScore_memLp C θ hθ k hk)
        have hmean : (∫ z, PairUStatistic.pairAverage n (regularPairScore θ k hk) z ∂sampleLaw θ n) = b :=
          PairUStatistic.pairAverage_integral hn2 (fun i (z : Fin n → Observation d) => z i) hi hp
            (pairWindowScore_measurable _ (regularObservationLabel_measurable k hk) Prod.snd measurable_snd θ.variance)
            (regularPairScore_memLp C θ hθ k hk)
        have hEq : (∫ z, PairUStatistic.pairAverage n (regularPairScore θ k hk) z ^ 2 ∂sampleLaw θ n) =
            (∫ z, (PairUStatistic.pairAverage n (regularPairScore θ k hk) z - b) ^ 2 ∂sampleLaw θ n) + b ^ 2 := by
          have hv := variance_eq_sub hS'; have hc := variance_eq_integral hS'.aemeasurable
          change variance (fun z => PairUStatistic.pairAverage n (regularPairScore θ k hk) z) (sampleLaw θ n) =
            (∫ z, PairUStatistic.pairAverage n (regularPairScore θ k hk) z ^ 2 ∂sampleLaw θ n) -
            (∫ z, PairUStatistic.pairAverage n (regularPairScore θ k hk) z ∂sampleLaw θ n) ^ 2 at hv
          change variance (fun z => PairUStatistic.pairAverage n (regularPairScore θ k hk) z) (sampleLaw θ n) =
            ∫ z, (PairUStatistic.pairAverage n (regularPairScore θ k hk) z -
              ∫ z, PairUStatistic.pairAverage n (regularPairScore θ k hk) z ∂sampleLaw θ n) ^ 2 ∂sampleLaw θ n at hc
          rw [hmean] at hv hc; linarith
        have hfluct := PairUStatistic.pairAverage_centered_sq_le hn2 (fun i (z : Fin n → Observation d) => z i) hi hp
          (pairWindowScore_measurable _ (regularObservationLabel_measurable k hk) Prod.snd measurable_snd θ.variance)
          (regularPairScore_memLp C θ hθ k hk) (pairWindowScore_symmetric _ Prod.snd θ.variance)
        have hr : (∫ x, (∫ y, regularPairScore θ k hk (x, y) ∂observationLaw θ) ^ 2 ∂observationLaw θ) ≤
            2 * (C.densityUpper / (k : ℝ) ^ d) ^ 2 * Rrow := by
          refine (regularPairScore_row_energy_le C θ hθ k hk).trans ?_
          dsimp [Rrow]; rw [abs_of_nonneg hV0]
          have := (responseSecondBound_pos C).le; gcongr
        have hker : (∫ z, regularPairScore θ k hk z ^ 2 ∂(observationLaw θ).prod (observationLaw θ)) ≤
            Rker * (C.densityUpper / (k : ℝ) ^ d) := by
          refine (regularPairScore_kernel_energy_le C θ hθ k hk).trans ?_
          dsimp [Rker]; have := regularGridCollisionMass_upper C θ hθ k hk
          have : 0 ≤ regularGridCollisionMass θ k hk := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have : θ.variance ^ 2 ≤ C.varianceUpper ^ 2 := pow_le_pow_left₀ hV0 hVU 2
          have := (responseFourthBound_pos C).le; gcongr
        have hbm : b ^ 2 ≤ ((regularGridOscillation C k ^ 2 / 2) * (C.densityUpper / (k : ℝ) ^ d)) ^ 2 :=
          pow_le_pow_left₀ (regularPairScore_mean_nonneg C θ hθ k hk)
            ((regularPairScore_mean_le C θ hθ k hk).trans (mul_le_mul_of_nonneg_left (regularGridCollisionMass_upper C θ hθ k hk) (by positivity))) 2
        simp_rw [hsc_eq]; rw [hEq]
        refine add_le_add (hfluct.trans ((add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
          (mul_le_mul_of_nonneg_left hker (by positivity))).trans_eq (by ring))) hbm
      have hexpl : (∫ z, (est.val z - θ.variance) ^ 2 ∂sampleLaw θ n) ≤
          (64 * C.densityUpper ^ 2 * Rrow + 32 * C.densityUpper ^ 2 * C.varianceUpper ^ 2) / (n : ℝ) +
          (16 * C.densityUpper * (Rker + C.varianceUpper ^ 2)) * (k : ℝ) ^ d / ((n : ℝ) * (n - 1 : ℕ)) +
          2 * C.densityUpper ^ 2 * regularGridOscillation C k ^ 4 := by
        have hb := hM.trans (mul_le_mul_of_nonneg_left (add_le_add hS2m (mul_le_mul_of_nonneg_left hDfluct (sq_nonneg _)))
          (by positivity : 0 ≤ 2 / fl ^ 2))
        change (∫ z, (est.val z - θ.variance) ^ 2 ∂sampleLaw θ n) ≤ _ at hb
        convert hb using 1
        dsimp [fl]; field_simp [hk0.ne', hn0.ne', hn1.ne', pow_ne_zero d hk0.ne']; ring
      have hosc : regularGridOscillation C k ^ 4 = Rbias * (k : ℝ) ^ (-4 * elementarySmoothness C) := by
        have hpart : ((Real.sqrt d * (1 / (k : ℝ))) ^ elementarySmoothness C) ^ 4 =
            (Real.sqrt d) ^ (4 * elementarySmoothness C) * (k : ℝ) ^ (-4 * elementarySmoothness C) := by
          rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), mul_pow,
            ← Real.rpow_mul_natCast (Real.sqrt_nonneg _), ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 / (k : ℝ)),
            one_div, Real.inv_rpow hk0.le, ← Real.rpow_neg hk0.le]
          congr 2 <;> ring
        unfold regularGridOscillation; dsimp [Rbias]; rw [mul_pow, hpart]; ring
      rw [hosc] at hexpl
      refine hexpl.trans ?_
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hn1' : 0 < (n : ℝ) - 1 := by exact_mod_cast (by omega : 0 < n - 1)
      let c1 := 64 * C.densityUpper ^ 2 * Rrow + 32 * C.densityUpper ^ 2 * C.varianceUpper ^ 2
      let c2 := 16 * C.densityUpper * (Rker + C.varianceUpper ^ 2)
      let c3 := 2 * C.densityUpper ^ 2 * Rbias
      have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
      have hc2 : 0 ≤ c2 := by dsimp [c2]; positivity
      have hc3 : 0 ≤ c3 := by dsimp [c3]; positivity
      have h1 := mul_le_mul_of_nonneg_right (show c1 ≤ K by dsimp [K, c1, c2, c3] at *; linarith) (show 0 ≤ 1 / (n : ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_right (show c2 ≤ K by dsimp [K, c1, c2, c3] at *; linarith) (show 0 ≤ (k : ℝ) ^ d / ((n : ℝ) * ((n : ℝ) - 1)) by positivity)
      have h3 := mul_le_mul_of_nonneg_right (show c3 ≤ K by dsimp [K, c1, c2, c3] at *; linarith) (Real.rpow_pos_of_pos hk0 (-4 * elementarySmoothness C)).le
      dsimp [c1, c2, c3] at h1 h2 h3; linarith [show c1 / (n : ℝ) = c1 * (1 / (n : ℝ)) by ring,
        show c2 * (k : ℝ) ^ d / ((n : ℝ) * ((n : ℝ) - 1)) = c2 * ((k : ℝ) ^ d / ((n : ℝ) * ((n : ℝ) - 1))) by ring]
    have hrms := (ENNReal.rpow_le_rpow ((minimaxRisk_le_worstCaseRisk C est).trans hwcr) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    rw [ENNReal.ofReal_rpow_of_nonneg hM0 (by norm_num), ← Real.sqrt_eq_rpow] at hrms
    refine hrms.trans (ENNReal.ofReal_mono ?_)
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hnR0 : 0 < (n : ℝ) := by positivity
    have hfirst : (k : ℝ) ^ d / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 * ((k : ℝ) ^ d / (n : ℝ) ^ 2) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (n : ℝ) ^ 2 / 2) (by nlinarith : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1))).trans_eq (by ring)
    have hvar := mul_le_mul_of_nonneg_left (lowSmoothnessGrid_pair_variance_budget (d := d) (elementarySmoothness_pos C) (by linarith : 1 ≤ (n : ℝ))) (by norm_num : (0 : ℝ) ≤ 2)
    have hbias := lowSmoothnessGrid_pair_bias_budget (d := d) (elementarySmoothness_pos C) (by linarith : 1 ≤ (n : ℝ))
    have henv : 1 / (n : ℝ) + (k : ℝ) ^ d / ((n : ℝ) * ((n : ℝ) - 1)) + (k : ℝ) ^ (-4 * elementarySmoothness C) ≤
        (2 * (5 : ℝ) ^ d + 1) * (1 / (n : ℝ) + (n : ℝ) ^ (-8 * elementarySmoothness C / ((d : ℝ) + 4 * elementarySmoothness C))) := by
      dsimp [k] at hfirst ⊢
      nlinarith only [hfirst, hvar, hbias, show (0 : ℝ) ≤ 2 * (5 : ℝ) ^ d * (1 / (n : ℝ)) by positivity]
    have hsq := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left henv hK.le)).trans_eq
      (by rw [← mul_assoc, Real.sqrt_mul (by positivity)])
    have hadd : Real.sqrt (1 / (n : ℝ) + (n : ℝ) ^ (-8 * elementarySmoothness C / ((d : ℝ) + 4 * elementarySmoothness C))) ≤
        (n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-4 * elementarySmoothness C / ((d : ℝ) + 4 * elementarySmoothness C)) := by
      have h1 : Real.sqrt (1 / (n : ℝ)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg hnR0.le]
      have h2 : Real.sqrt ((n : ℝ) ^ (-8 * elementarySmoothness C / ((d : ℝ) + 4 * elementarySmoothness C))) =
          (n : ℝ) ^ (-4 * elementarySmoothness C / ((d : ℝ) + 4 * elementarySmoothness C)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnR0.le]; congr 1; ring
      rw [← h1, ← h2]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 / (n : ℝ) by positivity),
        Real.sq_sqrt (Real.rpow_nonneg hnR0.le (-8 * elementarySmoothness C / ((d : ℝ) + 4 * elementarySmoothness C))),
        mul_nonneg (Real.sqrt_nonneg (1 / (n : ℝ))) (Real.sqrt_nonneg ((n : ℝ) ^ (-8 * elementarySmoothness C / ((d : ℝ) + 4 * elementarySmoothness C))))]
    refine hsq.trans ((mul_le_mul_of_nonneg_left hadd (Real.sqrt_nonneg _)).trans ?_)
    rw [hsm, he]; unfold lowSmoothnessScale
    have hmax1 := le_max_left ((n : ℝ) ^ (-(1 / 2 : ℝ))) ((n : ℝ) ^ (-(4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness))))
    have hmax2 := le_max_right ((n : ℝ) ^ (-(1 / 2 : ℝ))) ((n : ℝ) ^ (-(4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness))))
    have hm0 : 0 ≤ max ((n : ℝ) ^ (-(1 / 2 : ℝ))) ((n : ℝ) ^ (-(4 * C.smoothness / ((d : ℝ) + 4 * C.smoothness)))) :=
      (Real.rpow_nonneg hnR0.le _).trans hmax1
    dsimp [A]; nlinarith [Real.sqrt_nonneg (K * (2 * (5 : ℝ) ^ d + 1)), mul_nonneg hdiam.le hm0]
  · have hn1 : n = 1 := by omega
    subst n
    have hw : worstCaseRisk C (constantEstimator d 1 C.varianceLower) ≤ ENNReal.ofReal ((C.varianceUpper - C.varianceLower) ^ 2) :=
      iSup_le fun θ => constantEstimator_risk_bound C θ.val θ.property
    have hh := ENNReal.rpow_le_rpow ((minimaxRisk_le_worstCaseRisk C _).trans hw) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hdiam.le] at hh
    refine hh.trans (ENNReal.ofReal_mono ?_)
    simp only [lowSmoothnessScale, Nat.cast_one, Real.one_rpow, max_self, mul_one, A]
    linarith [Real.sqrt_nonneg (K * (2 * (5 : ℝ) ^ d + 1))]

end NearlyMinimax
