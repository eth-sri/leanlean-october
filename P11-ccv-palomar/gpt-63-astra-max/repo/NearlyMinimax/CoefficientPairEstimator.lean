module

public import NearlyMinimax.PairPilotMean

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Full two-stage variance of the paper's actual score and denominator. -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (θ : RegressionParameter d)
  (C : ModelConstants d) (m k : ℕ) (hk : 0 < k) (μ : Measure Ω)
  (bar : Covariate d × Covariate d → PairVector)
  (η : Ω → Covariate d × Covariate d → PairVector)

def pairEvaluationCoefficient : ℝ :=
  C.densityUpper / (m : ℝ) + (k : ℝ) ^ d / (2 * (m : ℝ) * (m - 1 : ℕ))

variable {k}

def pairPilotVarianceBase : ℝ :=
  2 * (∫ w, ‖bar w‖ ^ 2 ∂regularPairDesignMeasure θ k hk) +
    ∫ z : Ω × (Covariate d × Covariate d), ‖η z.1 z.2‖ ^ 2
      ∂μ.prod (regularPairDesignMeasure θ k hk)

theorem pairPilotVarianceBase_nonneg :
    0 ≤ pairPilotVarianceBase θ hk μ bar η := by
  unfold pairPilotVarianceBase
  positivity

end

section
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {d : ℕ} (C : ModelConstants d) (θ : RegressionParameter d) (hθ : Admissible C θ)
variable (k : ℕ) (hk : 0 < k)
variable (bar : Covariate d × Covariate d → PairVector)
variable (η : Ω → Covariate d × Covariate d → PairVector) (Cp W lam : ℝ)
variable (hp : PairPilotAssumptions θ k hk μ bar η Cp W lam)
variable {m : ℕ} (hm : 2 ≤ m) (X : Fin m → Ξ → Observation d)
variable (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν (observationLaw θ))
include hθ hp hm hind hX

end
end

section
/-! The actual numerator and the exact score identity for the paper's estimator. -/

namespace PairUStatistic
variable {P Ω E : Type*} [MeasurableSpace P] [MeasurableSpace Ω] [MeasurableSpace E]

theorem fieldPairAverage_add_smul {n : ℕ} {weight V : ℝ}
    {G H : P → E × E → ℝ} {X : Fin n → Ω → E} {z : P × Ω} :
    fieldPairAverage weight (fun p w => G p w + V * H p w) X z =
      fieldPairAverage weight G X z + V * fieldPairAverage weight H X z := by
  unfold fieldPairAverage pairAverage weightedSymmetrization
  simp only [Prod.swap_prod_mk]
  have hpoint : ∀ i j : Fin n,
      weight / 4 * (G z.1 (X i z.2, X j z.2) + V * H z.1 (X i z.2, X j z.2) +
        (G z.1 (X j z.2, X i z.2) + V * H z.1 (X j z.2, X i z.2))) =
      weight / 4 * (G z.1 (X i z.2, X j z.2) + G z.1 (X j z.2, X i z.2)) +
      V * (weight / 4 * (H z.1 (X i z.2, X j z.2) + H z.1 (X j z.2, X i z.2))) := by
    intros; ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end PairUStatistic

variable {Ω : Type*} {d : ℕ} {θ : RegressionParameter d} {k : ℕ} (hk : 0 < k)
  (bar : Covariate d × Covariate d → PairVector)
  (η : Ω → Covariate d × Covariate d → PairVector)

def pairPilotNumeratorKernel
    (p : Ω × Ω)
    (z : Observation d × Observation d) : ℝ :=
  sameLabelKernel (regularObservationLabel hk) z *
    ⟪pairPilotCoefficient bar η p.1 (pairCovariates z),
      InnerProductSpace.rankOne ℝ (pairResponseVector z.1.2 z.2.2)
        (pairResponseVector z.1.2 z.2.2)
          (pairPilotCoefficient bar η p.2 (pairCovariates z))⟫

theorem pairPilotNumeratorKernel_eq_score_add_noise :
    pairPilotNumeratorKernel hk bar η =
      (fun p z => pairPilotScoreKernel θ hk bar η p z +
        θ.variance * pairPilotNoiseKernel hk bar η p z) := by
  funext p z
  have hq : sameLabelKernel (regularObservationLabel hk) z =
      sameLabelKernel (regularGridCell hk) (z.1.1, z.2.1) := rfl
  simp only [pairPilotNumeratorKernel, pairPilotScoreKernel, pairPilotNoiseKernel,
    pairScoreFieldKernel, pairNoiseFieldKernel, pairCovariates, regularObservationLabel,
    pairScoreOperator, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    inner_sub_right, inner_smul_right]
  rw [hq]
  ring
end

section
/-! Risk of the actual independent-pilot ratio estimator, derived only from
primitive pilot moment and universal linear-test bounds. -/

def pairRiskBudget {d : ℕ} (C : ModelConstants d) (m k : ℕ)
    (Cp W lam B b a : ℝ) : ℝ :=
  (2 / a ^ 2) *
    (4 * pairEvaluationCoefficient C m k *
      ((2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * responseOperatorEnergyBound C * C.densityUpper) +
    3 * lam * (2 * C.holderBound ^ 2 + 1) ^ 2 * B +
    2 * ((C.densityUpper / 2) * b ^ 2) ^ 2 +
    C.varianceUpper ^ 2 *
      (8 * pairEvaluationCoefficient C m k *
        ((2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * C.densityUpper) + 6 * lam * B))

section
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {d : ℕ} (C : ModelConstants d) (θ : RegressionParameter d) (hθ : Admissible C θ)
variable (k : ℕ) (hk : 0 < k)
variable (bar : Covariate d × Covariate d → PairVector)
variable (η : Ω → Covariate d × Covariate d → PairVector) (Cp W lam : ℝ)
variable (hp : PairPilotAssumptions θ k hk μ bar η Cp W lam)
variable {m : ℕ} (hm : 2 ≤ m) (X : Fin m → Ξ → Observation d)
variable (hind : iIndepFun X ν) (hX : ∀ i, MeasurePreserving (X i) ν (observationLaw θ))
include hθ hp hm hind hX

/-- Extended-real MSE of the actual floored and clipped ratio. All moments,
conditional means, denominator positivity, and covariance bounds are derived. -/
theorem common_pair_ratio_risk_le (b a : ℝ) (ha : 0 < a)
    (hresidual : ∀ᵐ w ∂regularPairDesignMeasure θ k hk,
      |⟪bar w, pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤ b)
    (hfloor : 2 * a ≤ ∫ p, pairPilotNoiseMean θ hk bar η p ∂μ.prod μ) :
    (∫⁻ z, ENNReal.ofReal
      ((stabilizedRatio C.varianceLower C.varianceUpper a
        (PairUStatistic.fieldPairAverage ((k : ℝ) ^ d) (pairPilotNumeratorKernel hk bar η) X)
        (PairUStatistic.fieldPairAverage ((k : ℝ) ^ d) (pairPilotNoiseKernel hk bar η) X) z -
          θ.variance) ^ 2) ∂(μ.prod μ).prod ν) ≤
    ENNReal.ofReal (pairRiskBudget C m k Cp W lam
      (pairPilotVarianceBase θ hk μ bar η) b a) := by
  let := observationLaw_isProbability C θ hθ
  let S := PairUStatistic.fieldPairAverage ((k : ℝ) ^ d) (pairPilotScoreKernel θ hk bar η) X
  let D := PairUStatistic.fieldPairAverage ((k : ℝ) ^ d) (pairPilotNoiseKernel hk bar η) X
  let N := PairUStatistic.fieldPairAverage ((k : ℝ) ^ d) (pairPilotNumeratorKernel hk bar η) X
  have hmc := pairPilotCoefficient_measurable hp
  have hmS : Measurable S := PairUStatistic.fieldPairAverage_measurable _
    (rawModelPairScore_measurable hk hmc) (fun i => (hX i).measurable)
  have hmD : Measurable D := PairUStatistic.fieldPairAverage_measurable _
    (rawModelPairNoise_measurable hk hmc) (fun i => (hX i).measurable)
  have hS : MemLp S 2 ((μ.prod μ).prod ν) := PairUStatistic.fieldPairAverage_memLp _
    (pairPilotScoreKernel_memLp hθ hp) hind hX
  have hD : MemLp D 2 ((μ.prod μ).prod ν) := PairUStatistic.fieldPairAverage_memLp _
    (pairPilotNoiseKernel_memLp hθ hp) hind hX
  have he : N = fun z => S z + θ.variance * D z := by
    funext z
    dsimp [N, S, D]
    rw [pairPilotNumeratorKernel_eq_score_add_noise]
    exact PairUStatistic.fieldPairAverage_add_smul
  have hmN : Measurable N := by rw [he]; exact hmS.add (hmD.const_mul _)
  have hdif : (fun z => N z - θ.variance * D z) = S := by
    rw [he]
    funext z
    ring
  have hvlo := hθ.2.2.2.2.2.1
  have hvhi := hθ.2.2.2.2.2.2.1
  have hr := stabilized_ratio_lintegral_mse_le hmN hmD (by rw [hdif]; exact hS) hD
    ha hvlo hvhi (C.varianceLower_pos.le.trans hvlo) hfloor
  have hpoint := fun z => congrFun hdif z
  simp_rw [hpoint] at hr
  have hM := pairPilotAssumptions_meanConditions hθ hp
  have hb := pairPilotScoreMean_abs_bias_le hθ hM hresidual
  have hb2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hb2
  have hSv :
      (∫ z, (PairUStatistic.fieldPairAverage ((k : ℝ) ^ d)
        (pairPilotScoreKernel θ hk bar η) X z -
          ∫ p, pairPilotScoreMean θ hk bar η p ∂μ.prod μ) ^ 2 ∂(μ.prod μ).prod ν) ≤
        2 * pairEvaluationCoefficient C m k *
          ((2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * responseOperatorEnergyBound C * C.densityUpper) +
        (3 / 2) * lam * (2 * C.holderBound ^ 2 + 1) ^ 2 *
          pairPilotVarianceBase θ hk μ bar η := by
    let := observationLaw_isProbability C θ hθ
    have hM := pairPilotAssumptions_meanConditions hθ hp
    obtain ⟨hmean, hvar⟩ := pairPilotScoreMean_variance_le hθ hM
    have hmeas := @rawModelPairScore_measurable _ _ _ θ k hk
      _ (pairPilotCoefficient_measurable hp)
    have hL2 := pairPilotScoreKernel_memLp hθ hp
    have hkp : 0 < (k : ℝ) ^ d := pow_pos (by exact_mod_cast hk) d
    have hpplus : 0 ≤ C.densityUpper := by linarith [C.one_lt_densityUpper]
    have hr := PairUStatistic.fieldPairAverage_centered_sq_le
      (π := μ.prod μ) (ν := ν) (μ := observationLaw θ)
      (G := pairPilotScoreKernel θ hk bar η)
      (cap := C.densityUpper / (k : ℝ) ^ d) (bound := C.densityUpper) hm hind hX (regularObservationLabel_measurable (d := d))
      hmeas hL2
      (fun p x y hxy => by simp [rawModelPairScore, pairPilotScoreKernel, pairScoreFieldKernel,
        regularObservationLabel, pairCovariates, sameLabelKernel] at hxy ⊢; exact hxy.elim)
      hkp (div_nonneg hpplus hkp.le)
      (fun i => by
        rw [regularObservationLabel_mass hθ]
        exact regularGridProbability_cap hθ hk i)
      (by rw [mul_div_cancel₀ _ hkp.ne']) (by
        have hb := pairPilotVarianceBase_nonneg θ hk μ bar η
        have hl := hp.lamNonnegative
        positivity) hmean hvar
    have he := pairPilotScoreKernel_energy_le hθ hp
    have hE : (k : ℝ) ^ d *
        (∫ z : (Ω × Ω) × (Observation d × Observation d),
          pairPilotScoreKernel θ hk bar η z.1 z.2 ^ 2
            ∂(μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ))) ≤
        (2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * responseOperatorEnergyBound C * C.densityUpper := by
      apply (mul_le_mul_of_nonneg_left he hkp.le).trans_eq
      field_simp
    have heval : 0 ≤ pairEvaluationCoefficient C m k := by unfold pairEvaluationCoefficient; positivity
    apply hr.trans
    change 2 * pairEvaluationCoefficient C m k * _ + 2 *
      ((3 / 4) * lam * (2 * C.holderBound ^ 2 + 1) ^ 2 * pairPilotVarianceBase θ hk μ bar η) ≤ _
    nlinarith
  have hDv :
      (∫ z, (PairUStatistic.fieldPairAverage ((k : ℝ) ^ d)
        (pairPilotNoiseKernel hk bar η) X z -
          ∫ p, pairPilotNoiseMean θ hk bar η p ∂μ.prod μ) ^ 2 ∂(μ.prod μ).prod ν) ≤
        8 * pairEvaluationCoefficient C m k *
          ((2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * C.densityUpper) +
        6 * lam * pairPilotVarianceBase θ hk μ bar η := by
    let := observationLaw_isProbability C θ hθ
    have hM := pairPilotAssumptions_meanConditions hθ hp
    obtain ⟨hmean, hvar⟩ := pairPilotNoiseMean_variance_le hθ hM
    have hmeas := rawModelPairNoise_measurable hk
      (pairPilotCoefficient_measurable hp)
    have hL2 := pairPilotNoiseKernel_memLp hθ hp
    have hkp : 0 < (k : ℝ) ^ d := pow_pos (by exact_mod_cast hk) d
    have hpplus : 0 ≤ C.densityUpper := by linarith [C.one_lt_densityUpper]
    have hd0 : 0 ≤ 3 * lam * pairPilotVarianceBase θ hk μ bar η := by
      have hb := pairPilotVarianceBase_nonneg θ hk μ bar η
      have hl := hp.lamNonnegative
      positivity
    have hr := PairUStatistic.fieldPairAverage_centered_sq_le
      (π := μ.prod μ) (ν := ν) (μ := observationLaw θ)
      (G := pairPilotNoiseKernel hk bar η)
      (cap := C.densityUpper / (k : ℝ) ^ d) (bound := C.densityUpper) hm hind hX (regularObservationLabel_measurable (d := d))
      hmeas hL2
      (fun p x y hxy => by simp [rawModelPairNoise, pairPilotNoiseKernel, pairNoiseFieldKernel,
        regularObservationLabel, pairCovariates, sameLabelKernel] at hxy ⊢; exact hxy.elim)
      hkp (div_nonneg hpplus hkp.le)
      (fun i => by
        rw [regularObservationLabel_mass hθ]
        exact regularGridProbability_cap hθ hk i)
      (by rw [mul_div_cancel₀ _ hkp.ne']) hd0 hmean hvar
    have he := pairPilotNoiseKernel_energy_le hθ hp
    have hE : (k : ℝ) ^ d *
        (∫ z : (Ω × Ω) × (Observation d × Observation d),
          pairPilotNoiseKernel hk bar η z.1 z.2 ^ 2
            ∂(μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ))) ≤
        4 * (2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * C.densityUpper := by
      apply (mul_le_mul_of_nonneg_left he hkp.le).trans_eq
      field_simp
    have heval : 0 ≤ pairEvaluationCoefficient C m k := by unfold pairEvaluationCoefficient; positivity
    apply hr.trans
    change 2 * pairEvaluationCoefficient C m k * _ + 2 *
      (3 * lam * pairPilotVarianceBase θ hk μ bar η) ≤ _
    nlinarith
  let ρ := (μ.prod μ).prod ν
  let c := ∫ p, pairPilotScoreMean θ hk bar η p ∂μ.prod μ
  have hSb : (∫ z, S z ^ 2 ∂ρ) ≤ 2 * (∫ z, (S z - c) ^ 2 ∂ρ) + 2 * c ^ 2 := by
    have hc : MemLp (fun z => S z - c) 2 ρ := hS.sub (memLp_const c)
    have hiR : Integrable (fun z => 2 * (S z - c) ^ 2 + 2 * c ^ 2) ρ :=
      (hc.integrable_sq.const_mul 2).add (integrable_const (2 * c ^ 2))
    have h :=
      integral_mono hS.integrable_sq hiR (fun z => by nlinarith [sq_nonneg (S z - 2 * c)])
    rw [integral_add (hc.integrable_sq.const_mul 2) (integrable_const _), integral_const_mul] at h
    simpa using h
  apply hr.trans
  apply ENNReal.ofReal_mono
  unfold pairRiskBudget
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 / a ^ 2)
  apply add_le_add
  · change (∫ z, S z ^ 2 ∂(μ.prod μ).prod ν) ≤ _
    nlinarith
  gcongr

end
end

section
/-! The paper's pointwise pilot budget supplies the actual spatial energy. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ} {C : ModelConstants d} {θ : RegressionParameter d} (hθ : Admissible C θ)
variable {k : ℕ} {hk : 0 < k}
variable {bar : Covariate d × Covariate d → PairVector}
variable {η : Ω → Covariate d × Covariate d → PairVector} {Cp W lam : ℝ}
variable (hp : PairPilotAssumptions θ k hk μ bar η Cp W lam)
include hθ hp

theorem pairPilotVarianceBase_le :
    pairPilotVarianceBase θ hk μ bar η ≤ C.densityUpper * (2 * Cp ^ 2 + Cp * W) := by
  let := regularPairDesignMeasure_isFinite θ hθ hk
  have hb := regularPairDesignMeasure_ae_of_supported hp.barBound
  have hbarE : (∫ w, ‖bar w‖ ^ 2 ∂regularPairDesignMeasure θ k hk) ≤
      Cp ^ 2 * (regularPairDesignMeasure θ k hk).real univ := by
    have h := integral_mono_ae
      (MemLp.of_bound hp.barMeasurable.aestronglyMeasurable Cp hb).norm.integrable_sq (integrable_const (Cp ^ 2))
      (hb.mono (fun w hw => pow_le_pow_left₀ (norm_nonneg _) hw 2))
    simpa only [integral_const, smul_eq_mul, mul_comm] using h
  have hnoiseE := PilotFields.joint_energy_le_of_uniform_sections hp.noiseMeasurable
    (regularPairDesignMeasure_ae_of_supported hp.noiseSection)
    (mul_nonneg hp.constantNonnegative hp.budgetNonnegative)
      (regularPairDesignMeasure_ae_of_supported hp.noiseEnergy)
  have hmass := (regularPairDesignMeasure_mass_bounds θ hθ hk).2
  have hbarU := mul_le_mul_of_nonneg_left hmass (sq_nonneg Cp)
  have hnoiseU := mul_le_mul_of_nonneg_left hmass
    (mul_nonneg hp.constantNonnegative hp.budgetNonnegative)
  unfold pairPilotVarianceBase
  nlinarith
end

/-! Numerical reduction of the exact pair-risk budget to the paper's RMS rate. -/

section
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] (μ : Measure Ω)
  (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {d : ℕ}
  (C : ModelConstants d) {m : ℕ} (θ : RegressionParameter d) (hθ : Admissible C θ)
  (n k : ℕ) (hk : 0 < k)

def pairFluctuationScale : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ + Real.sqrt ((k : ℝ) ^ d) / (n : ℝ)

theorem pairFluctuationScale_nonneg :
    0 ≤ pairFluctuationScale (d := d) n k := by unfold pairFluctuationScale; positivity

theorem pairFluctuationScale_sq_lower (hn : 0 < n) :
    1 / (n : ℝ) + (k : ℝ) ^ d / (n : ℝ) ^ 2 ≤ pairFluctuationScale (d := d) n k ^ 2 := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hk0 : 0 ≤ (k : ℝ) ^ d := by positivity
  have ha : ((Real.sqrt (n : ℝ))⁻¹) ^ 2 = 1 / (n : ℝ) := by
    simp
  have hb : (Real.sqrt ((k : ℝ) ^ d) / (n : ℝ)) ^ 2 = (k : ℝ) ^ d / (n : ℝ) ^ 2 := by
    grind
  have hab : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt ((k : ℝ) ^ d) / (n : ℝ)) := by positivity
  unfold pairFluctuationScale
  nlinarith

def pairRateSquaredConstant (Cp c a : ℝ) : ℝ :=
  (2 / a ^ 2) *
    ((4 * responseOperatorEnergyBound C * C.densityUpper + 8 * C.varianceUpper ^ 2 * C.densityUpper) *
      (4 * (C.densityUpper / c + 1 / c ^ 2) * (1 + Cp) ^ 4) +
    (3 * (2 * C.holderBound ^ 2 + 1) ^ 2 + 6 * C.varianceUpper ^ 2) *
      (2 * C.densityUpper * (1 + Cp) ^ 4) + C.densityUpper ^ 2 / 2)

theorem pairRateSquaredConstant_pos
    {Cp c a : ℝ} (hCp : 0 ≤ Cp) (hc : 0 < c) (ha : 0 < a) :
    0 < pairRateSquaredConstant C Cp c a := by
  have hpp : 0 < C.densityUpper := by linarith [C.one_lt_densityUpper]
  have hEB := responseOperatorEnergyBound_pos C
  unfold pairRateSquaredConstant
  positivity

theorem pairRiskBudget_rate_le
    {n m k : ℕ} (hn : 0 < n) (hm : 2 ≤ m) {Cp W lam B b c a : ℝ}
    (hCp : 0 ≤ Cp) (hW : 0 ≤ W) (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (hc : 0 < c) (ha : 0 < a) (hsize : c * (n : ℝ) ≤ m)
    (hlamBudget : lam ≤ Cp ^ 2 * W / n)
    (hBBudget : B ≤ C.densityUpper * (2 * Cp ^ 2 + Cp * W)) :
    pairRiskBudget C m k Cp W lam B b a ≤ pairRateSquaredConstant C Cp c a *
      (b ^ 2 + pairFluctuationScale (d := d) n k * (1 + W)) ^ 2 := by
  let P := 1 + Cp
  let t := pairFluctuationScale (d := d) n k
  let R := t * (1 + W)
  let E := C.densityUpper / c + 1 / c ^ 2
  let F := 2 * Cp ^ 2 + 2 * Cp * W
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpp : 0 ≤ C.densityUpper := by linarith [C.one_lt_densityUpper]
  have hEB := (responseOperatorEnergyBound_pos C).le
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have ht : 0 ≤ t := pairFluctuationScale_nonneg n k
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hCP : Cp ≤ P ^ 2 := by dsimp [P]; nlinarith only [hCp, sq_nonneg Cp]
  have hC2P : Cp ^ 2 ≤ P ^ 2 := by dsimp [P]; nlinarith only [hCp]
  have hCW := mul_le_mul_of_nonneg_right hCP hW
  have hFb : F ≤ 2 * P ^ 2 * (1 + W) := by dsimp [F]; nlinarith only [hC2P, hCW]
  have hF2 : F ^ 2 ≤ 4 * P ^ 4 * (1 + W) ^ 2 := by
    apply (pow_le_pow_left₀ hF hFb 2).trans_eq
    ring
  have he :
      pairEvaluationCoefficient C m k ≤
        (C.densityUpper / c + 1 / c ^ 2) * pairFluctuationScale (d := d) n k ^ 2 := by
    have hn0 : 0 < (n : ℝ) := by positivity
    have hm0 : 0 < (m : ℝ) := by positivity
    have hpp : 0 ≤ C.densityUpper := by linarith [C.one_lt_densityUpper]
    have hk0 : 0 ≤ (k : ℝ) ^ d := by positivity
    have hm1 : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
    have hmsq :=
      pow_le_pow_left₀ (by positivity) hsize 2
    have hden : c ^ 2 * (n : ℝ) ^ 2 ≤ 2 * (m : ℝ) * (m - 1 : ℕ) := by
      have h := mul_le_mul_of_nonneg_left hm1 hm0.le
      nlinarith
    have hfirst :=
      div_le_div_of_nonneg_left hpp (by positivity) hsize
    have hsecond :=
      div_le_div_of_nonneg_left hk0 (by positivity) hden
    have hA : 0 ≤ C.densityUpper / c + 1 / c ^ 2 := by positivity
    have h1 : C.densityUpper / c ≤ C.densityUpper / c + 1 / c ^ 2 := le_add_of_nonneg_right (by positivity)
    have h2 : 1 / c ^ 2 ≤ C.densityUpper / c + 1 / c ^ 2 := le_add_of_nonneg_left (by positivity)
    calc
      _ ≤ C.densityUpper / (c * n) + (k : ℝ) ^ d / (c ^ 2 * (n : ℝ) ^ 2) :=
        add_le_add hfirst hsecond
      _ = (C.densityUpper / c) * (1 / (n : ℝ)) +
          (1 / c ^ 2) * ((k : ℝ) ^ d / (n : ℝ) ^ 2) := by ring
      _ ≤ (C.densityUpper / c + 1 / c ^ 2) *
          (1 / (n : ℝ) + (k : ℝ) ^ d / (n : ℝ) ^ 2) := by
        have ha := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (n : ℝ))
        have hb := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (k : ℝ) ^ d / (n : ℝ) ^ 2)
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (pairFluctuationScale_sq_lower n k hn) hA
  have hEt : 0 ≤ pairEvaluationCoefficient C m k := by unfold pairEvaluationCoefficient; positivity
  have hEF : pairEvaluationCoefficient C m k * F ^ 2 ≤ 4 * E * P ^ 4 * R ^ 2 := by
    have h := mul_le_mul he hF2 (sq_nonneg F) (by positivity)
    apply h.trans_eq
    dsimp only [E, t, R]
    ring
  have hBb : B ≤ 2 * C.densityUpper * P ^ 2 * (1 + W) := by
    have h := mul_le_mul_of_nonneg_left (show 2 * Cp ^ 2 + Cp * W ≤ 2 * P ^ 2 * (1 + W) by nlinarith only [hC2P, hCW, mul_nonneg (sq_nonneg P) hW]) hpp
    apply (hBBudget.trans h).trans_eq
    ring
  have hLamSmall : lam ≤ P ^ 2 * W / (n : ℝ) := hlamBudget.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC2P hW) hn0.le)
  have hLamB : lam * B ≤ 2 * C.densityUpper * P ^ 4 * R ^ 2 := by
    have hmB := mul_le_mul hLamSmall hBb hB (by positivity : 0 ≤ P ^ 2 * W / (n : ℝ))
    have hW2 : W * (1 + W) ≤ (1 + W) ^ 2 := by nlinarith only [hW]
    have ht2 : 1 / (n : ℝ) ≤ t ^ 2 := by
      have h := pairFluctuationScale_sq_lower (d := d) n k hn
      have hk0 : 0 ≤ (k : ℝ) ^ d / (n : ℝ) ^ 2 := by positivity
      dsimp [t]
      linarith
    calc
      _ ≤ (P ^ 2 * W / (n : ℝ)) * (2 * C.densityUpper * P ^ 2 * (1 + W)) := hmB
      _ = (2 * C.densityUpper * P ^ 4) * (W * (1 + W)) * (1 / (n : ℝ)) := by ring
      _ ≤ (2 * C.densityUpper * P ^ 4) * (1 + W) ^ 2 * (1 / (n : ℝ)) := by gcongr
      _ ≤ (2 * C.densityUpper * P ^ 4) * (1 + W) ^ 2 * t ^ 2 := by gcongr
      _ = _ := by dsimp [R]; ring
  have hA0 : 0 ≤ 4 * responseOperatorEnergyBound C * C.densityUpper +
      8 * C.varianceUpper ^ 2 * C.densityUpper := by positivity
  have hL0 : 0 ≤ 3 * (2 * C.holderBound ^ 2 + 1) ^ 2 + 6 * C.varianceUpper ^ 2 := by positivity
  have hER := mul_le_mul_of_nonneg_left hEF hA0
  have hLR := mul_le_mul_of_nonneg_left hLamB hL0
  have hsR :=
    pow_le_pow_left₀ hR (le_add_of_nonneg_left (sq_nonneg b)) 2
  have hsb : b ^ 4 ≤ (b ^ 2 + R) ^ 2 := by
    have hh := pow_le_pow_left₀ (sq_nonneg b) (le_add_of_nonneg_right hR) 2
    simpa only [← pow_mul] using hh
  have hCR : 0 ≤ (4 * responseOperatorEnergyBound C * C.densityUpper +
      8 * C.varianceUpper ^ 2 * C.densityUpper) * (4 * E * P ^ 4) +
      (3 * (2 * C.holderBound ^ 2 + 1) ^ 2 + 6 * C.varianceUpper ^ 2) *
        (2 * C.densityUpper * P ^ 4) := by positivity
  have hCsb := mul_le_mul_of_nonneg_left hsb (by positivity : 0 ≤ C.densityUpper ^ 2 / 2)
  have hCsR := mul_le_mul_of_nonneg_left hsR hCR
  have hbudget : pairRiskBudget C m k Cp W lam B b a =
      (2 / a ^ 2) *
        ((4 * responseOperatorEnergyBound C * C.densityUpper + 8 * C.varianceUpper ^ 2 * C.densityUpper) *
          (pairEvaluationCoefficient C m k * F ^ 2) +
        (3 * (2 * C.holderBound ^ 2 + 1) ^ 2 + 6 * C.varianceUpper ^ 2) * (lam * B) +
        (C.densityUpper ^ 2 / 2) * b ^ 4) := by unfold pairRiskBudget F; ring
  rw [hbudget]
  unfold pairRateSquaredConstant
  change (2 / a ^ 2) * _ ≤ (2 / a ^ 2) * _ * (b ^ 2 + R) ^ 2
  rw [mul_assoc (2 / a ^ 2) _ ((b ^ 2 + R) ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 / a ^ 2)
  dsimp only [E, P] at hER hLR hCsR hCsb
  linarith only [hER, hLR, hCsR, hCsb]

/-! The paper's common pair-risk rate, under primitive pilot assumptions and
its original covariate-dependent conditional response model. -/

/-! A Borel pair estimator constructed directly from observable coefficient
fields, with its actual original-sample risk and minimax comparison. -/

def coefficientPairNumeratorKernel {Ω : Type*} {d : ℕ} {k : ℕ} (hk : 0 < k)
    (c : Ω → Covariate d × Covariate d → PairVector) (p : Ω × Ω)
    (z : Observation d × Observation d) : ℝ :=
  sameLabelKernel (regularObservationLabel hk) z *
    ⟪c p.1 (pairCovariates z), InnerProductSpace.rankOne ℝ
      (pairResponseVector z.1.2 z.2.2) (pairResponseVector z.1.2 z.2.2)
        (c p.2 (pairCovariates z))⟫

theorem coefficientPairNumeratorKernel_measurable
    {c : Ω → Covariate d × Covariate d → PairVector}
    (hmc : Measurable (fun z : Ω × (Covariate d × Covariate d) => c z.1 z.2)) :
    Measurable (fun z : (Ω × Ω) × (Observation d × Observation d) =>
      coefficientPairNumeratorKernel hk c z.1 z.2) := by
  have hm := PilotFields.maskedPilotKernel_measurable
    (c := fun x z => c x (pairCovariates z))
    (A := fun z : Observation d × Observation d => pairScoreOperator 0 z.1.2 z.2.2)
    (q := sameLabelKernel (regularObservationLabel (d := d) hk))
    (pilotOnObservations_measurable hmc)
    (observationPairScoreOperator_measurable_apply (d := d))
    (sameLabelKernel_measurable
      (regularObservationLabel_measurable (d := d)))
  change Measurable (fun z : (Ω × Ω) × (Observation d × Observation d) =>
    sameLabelKernel (regularObservationLabel hk) z.2 *
      ⟪c z.1.1 (pairCovariates z.2), pairScoreOperator 0 z.2.1.2 z.2.2.2
        (c z.1.2 (pairCovariates z.2))⟫) at hm
  simpa only [coefficientPairNumeratorKernel, pairScoreOperator,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, zero_smul, sub_zero] using hm

def coefficientPairStatistic
    (c : (Fin m → Observation d) → Covariate d × Covariate d → PairVector)
    (z : (((Fin m → Observation d) × (Fin m → Observation d)) × (Fin m → Observation d))) : ℝ :=
  stabilizedRatio C.varianceLower C.varianceUpper (1 / 4)
    (PairUStatistic.fieldPairAverage ((k : ℝ) ^ d) (coefficientPairNumeratorKernel hk c)
      (fun i x => x i))
    (PairUStatistic.fieldPairAverage ((k : ℝ) ^ d) (rawModelPairNoise hk c)
      (fun i x => x i)) z

theorem coefficientPairStatistic_measurable
    {c : (Fin m → Observation d) → Covariate d × Covariate d → PairVector}
    (hmc : Measurable (fun z : (Fin m → Observation d) × (Covariate d × Covariate d) => c z.1 z.2)) :
    Measurable (coefficientPairStatistic C k hk c) := by
  exact stabilizedRatio_measurable C.varianceLower C.varianceUpper (1 / 4)
    (PairUStatistic.fieldPairAverage_measurable ((k : ℝ) ^ d)
      (G := coefficientPairNumeratorKernel hk c) (coefficientPairNumeratorKernel_measurable k hk hmc) (fun i => measurable_pi_apply i))
    (PairUStatistic.fieldPairAverage_measurable ((k : ℝ) ^ d)
      (G := rawModelPairNoise hk c) (rawModelPairNoise_measurable hk hmc) (fun i => measurable_pi_apply i))

end

variable {d n : ℕ} (C : ModelConstants d) {θ : RegressionParameter d}
  (hθ : Admissible C θ) (hn : 6 ≤ n) (k : ℕ) (hk : 0 < k)
  {c : (Fin (threeBlockSize n) → Observation d) → Covariate d × Covariate d → PairVector}
  (hmc : Measurable (fun z : (Fin (threeBlockSize n) → Observation d) ×
      (Covariate d × Covariate d) => c z.1 z.2))

def coefficientPairEstimator : Estimator d n :=
  threeBlockEstimator
    (coefficientPairStatistic_measurable C k hk hmc)

variable {C}

include hθ hn in
/-- Independent pilots and evaluation data arise from the original iid sample;
the coefficient field is observable and carries no unknown parameter. -/
theorem coefficientPairEstimator_rms_bound
    {bar : Covariate d × Covariate d → PairVector}
    {η : (Fin (threeBlockSize n) → Observation d) → Covariate d × Covariate d → PairVector}
    {Cp W b : ℝ} (heq : c = pairPilotCoefficient bar η)
    (hp : PairPilotAssumptions θ k hk (sampleLaw θ (threeBlockSize n)) bar η
      Cp W (Cp ^ 2 * W / (n : ℝ)))
    (hfirst : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, bar w 0 = 1)
    (hresidual : ∀ᵐ w ∂regularPairDesignMeasure θ k hk,
      |⟪bar w, pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤ b) :
    meanSquaredRisk (coefficientPairEstimator C k hk hmc) θ ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (pairRateSquaredConstant C Cp (1 / 4) (1 / 4)) *
        (b ^ 2 + pairFluctuationScale (d := d) n k * (1 + W))) := by
  let := observationLaw_isProbability C θ hθ
  let := sampleLaw_isProbability C θ hθ (threeBlockSize n)
  have h :
      (∫⁻ z, ENNReal.ofReal
        ((stabilizedRatio C.varianceLower C.varianceUpper (1 / 4)
          (PairUStatistic.fieldPairAverage ((k : ℝ) ^ d) (pairPilotNumeratorKernel hk bar η)
            (fun i x => x i))
          (PairUStatistic.fieldPairAverage ((k : ℝ) ^ d) (pairPilotNoiseKernel hk bar η)
            (fun i x => x i)) z -
            θ.variance) ^ 2) ∂((sampleLaw θ (threeBlockSize n)).prod (sampleLaw θ (threeBlockSize n))).prod
              (sampleLaw θ (threeBlockSize n))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (pairRateSquaredConstant C Cp (1 / 4) (1 / 4)) *
        (b ^ 2 + pairFluctuationScale (d := d) n k * (1 + W))) := by
    have hr := common_pair_ratio_risk_le (sampleLaw θ (threeBlockSize n)) (sampleLaw θ (threeBlockSize n)) C θ hθ k
      hk bar η Cp W _ hp (threeBlockSize_two_le hn) (fun i x => x i)
        (iIndepFun_pi (μ := fun _ : Fin (threeBlockSize n) => observationLaw θ)
          (X := fun _ => id) (fun _ => aemeasurable_id))
        (fun i => measurePreserving_eval (fun _ : Fin (threeBlockSize n) => observationLaw θ) i)
      b (1 / 4) (by norm_num) hresidual (by
        have hM := pairPilotAssumptions_meanConditions (C := C) (θ := θ) hθ
          (W := W) (lam := _) hp
        norm_num only [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num]
        exact @pairPilotNoiseMean_denominator_lower _ _ _ C θ hθ k hk (sampleLaw θ (threeBlockSize n)) _ bar η Cp _ hM
          hfirst)
    have h := hr.trans (ENNReal.ofReal_mono
      (pairRiskBudget_rate_le (k := k) (b := b) C (by omega : 0 < n) (threeBlockSize_two_le hn)
        hp.constantNonnegative hp.budgetNonnegative
        hp.lamNonnegative (pairPilotVarianceBase_nonneg θ hk (sampleLaw θ (threeBlockSize n)) bar η)
        (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 4) (threeBlockSize_fraction hn) le_rfl
        (pairPilotVarianceBase_le hθ hp)))
    have hC0 := (pairRateSquaredConstant_pos C hp.constantNonnegative (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 4)).le
    have hrms := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC0 (sq_nonneg _)) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hC0, Real.sqrt_sq (by
          have ht := pairFluctuationScale_nonneg (d := d) n k
          have hW := hp.budgetNonnegative
          positivity)] at hrms
    order
  unfold coefficientPairEstimator
  rw [threeBlockEstimator_risk_eq hθ]
  bound

theorem minimaxRMS_le_of_estimator_rms
    {T : Estimator d n} {B : ℝ≥0∞}
    (hT : ∀ θ : RegressionParameter d, Admissible C θ → meanSquaredRisk T θ ^ (1 / 2 : ℝ) ≤ B) :
    minimaxRMS C n ≤ B := by
  apply
    (ENNReal.rpow_le_rpow (minimaxRisk_le_worstCaseRisk C T)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
  let φ := ENNReal.orderIsoRpow (1 / 2 : ℝ) (by norm_num)
  change φ (⨆ θ : {θ : RegressionParameter d // Admissible C θ}, meanSquaredRisk T θ.val) ≤ B
  rw [φ.map_iSup]
  exact iSup_le (fun θ => hT θ.val θ.property)

end NearlyMinimax
