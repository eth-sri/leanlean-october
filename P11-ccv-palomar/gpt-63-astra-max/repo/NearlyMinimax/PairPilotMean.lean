module

public import NearlyMinimax.ElementaryUpper
public import NearlyMinimax.PilotFields

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

/-! The actual three-coordinate quadratic response operators used by the
paper's normalized pair statistic. -/

abbrev PairVector := EuclideanSpace ℝ (Fin 3)

def pairResponseVector (y y' : ℝ) : PairVector := WithLp.toLp 2 ![y', y, 1]

def pairCoordinateVector (i : Fin 3) : PairVector :=
  WithLp.toLp 2 (Pi.single i 1)

def pairNoiseOperator : PairVector →L[ℝ] PairVector :=
  InnerProductSpace.rankOne ℝ (pairCoordinateVector 0) (pairCoordinateVector 0) +
    InnerProductSpace.rankOne ℝ (pairCoordinateVector 1) (pairCoordinateVector 1)

section
variable (V y y' : ℝ)

def pairScoreOperator : PairVector →L[ℝ] PairVector :=
  InnerProductSpace.rankOne ℝ (pairResponseVector y y') (pairResponseVector y y') -
    V • pairNoiseOperator

theorem pairResponseVector_norm_sq :
    ‖pairResponseVector y y'‖ ^ 2 = y' ^ 2 + y ^ 2 + 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [pairResponseVector, Fin.sum_univ_succ, add_assoc]

end

theorem pairCoordinateVector_norm (i : Fin 3) : ‖pairCoordinateVector i‖ = 1 := by
  have hs : ‖pairCoordinateVector i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [pairCoordinateVector, Pi.single_apply, Finset.sum_ite_eq']
  nlinarith [norm_nonneg (pairCoordinateVector i)]

theorem pairNoiseOperator_norm_le : ‖pairNoiseOperator‖ ≤ 2 := by
  have h := norm_add_le
    (InnerProductSpace.rankOne ℝ (pairCoordinateVector 0) (pairCoordinateVector 0))
    (InnerProductSpace.rankOne ℝ (pairCoordinateVector 1) (pairCoordinateVector 1))
  norm_num only [InnerProductSpace.norm_rankOne, pairCoordinateVector_norm,
    one_mul] at h
  exact h

theorem pairScoreOperator_norm_sq_le (V y y' : ℝ) :
    ‖pairScoreOperator V y y'‖ ^ 2 ≤ 6 * (y ^ 4 + y' ^ 4 + 1) + 8 * V ^ 2 := by
  have hn : ‖pairScoreOperator V y y'‖ ≤ ‖pairResponseVector y y'‖ ^ 2 + 2 * |V| := by
    apply (norm_sub_le _ _).trans
    simp only [InnerProductSpace.norm_rankOne, norm_smul, Real.norm_eq_abs]
    have hp := mul_le_mul_of_nonneg_left pairNoiseOperator_norm_le (abs_nonneg V)
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hr : ‖pairResponseVector y y'‖ ^ 4 ≤ 3 * (y ^ 4 + y' ^ 4 + 1) := by
    rw [show ‖pairResponseVector y y'‖ ^ 4 = (‖pairResponseVector y y'‖ ^ 2) ^ 2 by ring,
      pairResponseVector_norm_sq]
    nlinarith [sq_nonneg (y ^ 2 - y' ^ 2), sq_nonneg (y ^ 2 - 1),
      sq_nonneg (y' ^ 2 - 1)]
  have hv := sq_abs V
  nlinarith [sq_nonneg (‖pairResponseVector y y'‖ ^ 2 - 2 * |V|)]

theorem pairResponseVector_continuous :
    Continuous (fun z : ℝ × ℝ => pairResponseVector z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  fun_prop

section
variable {d : ℕ} (C : ModelConstants d) (θ : RegressionParameter d)
  (w : Covariate d × Covariate d) (hθ : Admissible C θ) {k : ℕ} (hk : 0 < k)
  (cA cB : Covariate d × Covariate d → PairVector) (q : Covariate d × Covariate d → ℝ)
  (V : ℝ) (a b : PairVector) (y y' : ℝ)

theorem pairResponseVector_inner :
    ⟪a, pairResponseVector y y'⟫ = a 0 * y' + a 1 * y + a 2 := by
  simp only [PiLp.inner_apply, pairResponseVector, RCLike.inner_apply,
    conj_trivial]
  simp [Fin.sum_univ_succ]
  ring

theorem pairNoiseOperator_inner :
    ⟪a, pairNoiseOperator b⟫ = a 0 * b 0 + a 1 * b 1 := by
  simp only [pairNoiseOperator, ContinuousLinearMap.add_apply, inner_add_right,
    InnerProductSpace.inner_right_rankOne_apply]
  simp [pairCoordinateVector, PiLp.inner_apply, RCLike.inner_apply]

theorem pairScoreOperator_inner_polynomial (a b : PairVector) :
    ⟪a, pairScoreOperator V y y' b⟫ =
      (a 0 * b 0) * y' ^ 2 + (a 1 * b 1) * y ^ 2 +
      (a 0 * b 1 + a 1 * b 0) * (y * y') +
      (a 0 * b 2 + a 2 * b 0) * y' +
      (a 1 * b 2 + a 2 * b 1) * y + a 2 * b 2 -
      V * (a 0 * b 0 + a 1 * b 1) := by
  simp only [pairScoreOperator, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, inner_sub_right, inner_smul_right,
    InnerProductSpace.inner_right_rankOne_apply, pairResponseVector_inner,
    pairNoiseOperator_inner]
  rw [real_inner_comm, pairResponseVector_inner]
  ring

/-! Exact conditional quadratic-response means on the product of two error
laws. No bounded-response or higher pilot-moment assumption is used. -/

theorem product_pairScoreOperator_integral {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : E → ℝ} {Y' : F → ℝ} (hY : MemLp Y 2 μ) (hY' : MemLp Y' 2 ν)
    {f f' V : ℝ} (hm : (∫ x, Y x ∂μ) = f) (hm' : (∫ x, Y' x ∂ν) = f')
    (h2 : (∫ x, Y x ^ 2 ∂μ) = f ^ 2 + V)
    (h2' : (∫ x, Y' x ^ 2 ∂ν) = f' ^ 2 + V)
    {a b : PairVector} :
    (∫ z : E × F, ⟪a, pairScoreOperator V (Y z.1) (Y' z.2) b⟫ ∂μ.prod ν) =
      ⟪a, InnerProductSpace.rankOne ℝ (pairResponseVector f f') (pairResponseVector f f') b⟫ := by
  have hi := hY.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hi' := hY'.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h₀ := (hY'.integrable_sq.comp_snd μ).const_mul (a 0 * b 0)
  have h₁ := (hY.integrable_sq.comp_fst ν).const_mul (a 1 * b 1)
  have h₂ := (hi.mul_prod hi').const_mul (a 0 * b 1 + a 1 * b 0)
  have h₃ := (hi'.comp_snd μ).const_mul (a 0 * b 2 + a 2 * b 0)
  have h₄ := (hi.comp_fst ν).const_mul (a 1 * b 2 + a 2 * b 1)
  have h₅ : Integrable (fun _ : E × F => a 2 * b 2) (μ.prod ν) := integrable_const _
  have h₆ : Integrable (fun _ : E × F => V * (a 0 * b 0 + a 1 * b 1)) (μ.prod ν) :=
    integrable_const _
  have ha₀ := integral_add h₀ h₁
  have ha₁ := integral_add (h₀.add h₁) h₂
  have ha₂ := integral_add ((h₀.add h₁).add h₂) h₃
  have ha₃ := integral_add (((h₀.add h₁).add h₂).add h₃) h₄
  have ha₄ := integral_add ((((h₀.add h₁).add h₂).add h₃).add h₄) h₅
  have ha₅ := integral_sub (((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅) h₆
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at ha₀ ha₁ ha₂ ha₃ ha₄ ha₅
  simp_rw [pairScoreOperator_inner_polynomial]
  rw [ha₅, ha₄, ha₃, ha₂, ha₁, ha₀]
  have hs₀ : (∫ z : E × F, Y' z.2 ^ 2 ∂μ.prod ν) = f' ^ 2 + V := by
    refine Eq.trans ?_ h2'
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using
      integral_fun_snd (μ := μ) (ν := ν) (fun x => Y' x ^ 2)
  have hs₁ : (∫ z : E × F, Y z.1 ^ 2 ∂μ.prod ν) = f ^ 2 + V := by
    refine Eq.trans ?_ h2
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using
      integral_fun_fst (μ := μ) (ν := ν) (fun x => Y x ^ 2)
  simp only [integral_const_mul, integral_fun_snd, integral_fun_fst, integral_prod_mul,
    hm, hm', hs₀, hs₁, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const,
    InnerProductSpace.inner_right_rankOne_apply, pairResponseVector_inner]
  rw [real_inner_comm, pairResponseVector_inner]
  ring

theorem conditional_pairScoreOperator_integral {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (fun u : ℝ => u) 2 μ) (hν : MemLp (fun u : ℝ => u) 2 ν)
    (hmμ : (∫ u : ℝ, u ∂μ) = 0) (hmν : (∫ u : ℝ, u ∂ν) = 0)
    {V : ℝ} (h2μ : (∫ u : ℝ, u ^ 2 ∂μ) = V) (h2ν : (∫ u : ℝ, u ^ 2 ∂ν) = V)
    (f f' : ℝ) (a b : PairVector) :
    (∫ z : ℝ × ℝ, ⟪a, pairScoreOperator V (f + z.1) (f' + z.2) b⟫ ∂μ.prod ν) =
      ⟪a, InnerProductSpace.rankOne ℝ (pairResponseVector f f') (pairResponseVector f f') b⟫ := by
  have hY : MemLp (fun u : ℝ => f + u) 2 μ := (memLp_const f).add hμ
  have hY' : MemLp (fun u : ℝ => f' + u) 2 ν := (memLp_const f').add hν
  apply product_pairScoreOperator_integral hY hY' _ _
    (response_second_moment_of_centered_error hμ hmμ h2μ f)
    (response_second_moment_of_centered_error hν hmν h2ν f')
  · rw [integral_add (integrable_const _) (hμ.integrable (by norm_num)), hmμ]
    simp
  · rw [integral_add (integrable_const _) (hν.integrable (by norm_num)), hmν]
    simp

/-! The quadratic response means for arbitrary measurable pilot coefficient
fields under the paper's actual observation law. -/

def pairScoreFieldKernel
    (z : Observation d × Observation d) : ℝ :=
  q (z.1.1, z.2.1) * ⟪cA (z.1.1, z.2.1),
    pairScoreOperator θ.variance z.1.2 z.2.2 (cB (z.1.1, z.2.1))⟫

include hθ in
theorem pairScoreFieldKernel_mean
    (hi : Integrable (pairScoreFieldKernel θ cA cB q)
      ((observationLaw θ).prod (observationLaw θ))) :
    (∫ z, pairScoreFieldKernel θ cA cB q z ∂(observationLaw θ).prod (observationLaw θ)) =
      ∫ x : Covariate d × Covariate d, q x * ⟪cA x,
        InnerProductSpace.rankOne ℝ (pairResponseVector (θ.regression x.1) (θ.regression x.2))
          (pairResponseVector (θ.regression x.1) (θ.regression x.2)) (cB x)⟫
        ∂(designLaw θ).prod (designLaw θ) := by
  let := designLaw_isProbability C θ hθ
  rw [observationPair_integral_conditioning hθ hi]
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := designLaw θ) (ν := designLaw θ)).ae
      hθ.2.2.2.2.2.2.2,
    (Measure.quasiMeasurePreserving_snd (μ := designLaw θ) (ν := designLaw θ)).ae
      hθ.2.2.2.2.2.2.2] with x hx hx'
  change (∫ u : ℝ × ℝ, q x * ⟪cA x,
    pairScoreOperator θ.variance (θ.regression x.1 + u.1) (θ.regression x.2 + u.2) (cB x)⟫
      ∂(θ.errors x.1).prod (θ.errors x.2)) = _
  rw [integral_const_mul, conditional_pairScoreOperator_integral
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hx.2.1) ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hx'.2.1) hx.2.2.2.1 hx'.2.2.2.1 hx.2.2.2.2.1 hx'.2.2.2.2.1]

def pairNoiseFieldKernel
    (z : Observation d × Observation d) : ℝ :=
  q (z.1.1, z.2.1) * ⟪cA (z.1.1, z.2.1), pairNoiseOperator (cB (z.1.1, z.2.1))⟫

variable {cA cB q}

include hθ in
theorem pairNoiseFieldKernel_mean
    (hi : Integrable (pairNoiseFieldKernel cA cB q)
      ((observationLaw θ).prod (observationLaw θ))) :
    (∫ z, pairNoiseFieldKernel cA cB q z ∂(observationLaw θ).prod (observationLaw θ)) =
      ∫ x : Covariate d × Covariate d, q x * ⟪cA x, pairNoiseOperator (cB x)⟫
        ∂(designLaw θ).prod (designLaw θ) := by
  rw [observationPair_integral_conditioning hθ hi]
  apply integral_congr_ae
  filter_upwards [] with x
  change (∫ _u : ℝ × ℝ, q x * ⟪cA x, pairNoiseOperator (cB x)⟫
    ∂(θ.errors x.1).prod (θ.errors x.2)) = _
  simp

/-! Globally bounded versions of the population response operators, equal
to the original regression operators almost everywhere for the pair measure. -/

def boundedRegression
    (x : Covariate d) : ℝ := clip (-C.holderBound) C.holderBound (θ.regression x)

theorem boundedRegression_abs_le
    (x : Covariate d) : |boundedRegression C θ x| ≤ C.holderBound := by
  exact abs_le.2
    (clip_mem_Icc (x := θ.regression x)
      (show -C.holderBound ≤ C.holderBound by linarith [C.holderBound_pos]))

include hθ

theorem boundedRegression_measurable : Measurable (boundedRegression C θ) :=
  (clip_lipschitz _ _).continuous.measurable.comp hθ.2.1

theorem boundedRegression_eq_on_cube
    {x : Covariate d}
    (hx : x ∈ unitCube d) : boundedRegression C θ x = θ.regression x := by
  have h := abs_le.mp (admissible_regression_value_bound hθ hx)
  exact clip_target h.1 h.2

def boundedPairRegressionOperator : PairVector →L[ℝ] PairVector :=
  InnerProductSpace.rankOne ℝ
    (pairResponseVector (boundedRegression C θ w.1) (boundedRegression C θ w.2))
    (pairResponseVector (boundedRegression C θ w.1) (boundedRegression C θ w.2))

omit hθ

variable {θ C}

theorem boundedPairRegressionOperator_norm_le :
    ‖boundedPairRegressionOperator C θ w‖ ≤ 2 * C.holderBound ^ 2 + 1 := by
  rw [boundedPairRegressionOperator, InnerProductSpace.norm_rankOne, ← pow_two,
    pairResponseVector_norm_sq]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (boundedRegression_abs_le C θ w.1) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (boundedRegression_abs_le C θ w.2) 2
  simp only [sq_abs] at h1 h2
  linarith

theorem boundedPairRegressionOperator_symmetric :
    ⟪a, boundedPairRegressionOperator C θ w b⟫ = ⟪boundedPairRegressionOperator C θ w a, b⟫ := by
  simp only [boundedPairRegressionOperator, InnerProductSpace.rankOne_apply,
    inner_smul_right, inner_smul_left, real_inner_comm, starRingEnd_apply, star_trivial]
  ring

include hθ

theorem boundedPairRegressionOperator_measurable_apply :
    Measurable (fun z : (Covariate d × Covariate d) × PairVector =>
      boundedPairRegressionOperator C θ z.1 z.2) := by
  have hv :=
    pairResponseVector_continuous.measurable.comp
      (((boundedRegression_measurable C θ hθ).comp measurable_fst).prodMk
        ((boundedRegression_measurable C θ hθ).comp measurable_snd))
  simp only [boundedPairRegressionOperator, InnerProductSpace.rankOne_apply]
  have hs : Continuous (fun z : ℝ × PairVector => z.1 • z.2) :=
    continuous_fst.smul continuous_snd
  exact hs.measurable.comp (((hv.comp measurable_fst).inner measurable_snd).prodMk (hv.comp measurable_fst))

theorem regularPairDesignMeasure_cube_ae :
    ∀ᵐ w ∂regularPairDesignMeasure θ k hk, w.1 ∈ unitCube d ∧ w.2 ∈ unitCube d := by
  let := designLaw_isProbability C θ hθ
  apply (Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict).ae_le
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := designLaw θ) (ν := designLaw θ)).ae
      (designLaw_cube_ae θ),
    (Measure.quasiMeasurePreserving_snd (μ := designLaw θ) (ν := designLaw θ)).ae
      (designLaw_cube_ae θ)] with w hx hy
  simp [*]

theorem boundedPairRegressionOperator_eq_ae :
    boundedPairRegressionOperator C θ =ᵐ[regularPairDesignMeasure θ k hk]
      (fun w => InnerProductSpace.rankOne ℝ (pairResponseVector (θ.regression w.1) (θ.regression w.2))
        (pairResponseVector (θ.regression w.1) (θ.regression w.2))) := by
  filter_upwards [regularPairDesignMeasure_cube_ae hθ hk] with w hw
  simp only [boundedPairRegressionOperator, boundedRegression_eq_on_cube C θ hθ hw.1,
    boundedRegression_eq_on_cube C θ hθ hw.2]

end

section
/-! Actual same-cell pair conditional means and their two-pilot mean risk. -/

variable {Ω : Type*} [MeasurableSpace Ω]

def pairPilotCoefficient {d : ℕ} (bar : Covariate d × Covariate d → PairVector)
    (η : Ω → Covariate d × Covariate d → PairVector) (x : Ω)
    (w : Covariate d × Covariate d) : PairVector := bar w + η x w

section
variable {d : ℕ} {C : ModelConstants d} (θ : RegressionParameter d) (hθ : Admissible C θ)
  {k : ℕ} (hk : 0 < k) (bar : Covariate d × Covariate d → PairVector)
  (η : Ω → Covariate d × Covariate d → PairVector) (x : Ω × Ω)

def pairPilotScoreKernel :
    Observation d × Observation d → ℝ :=
  pairScoreFieldKernel θ (pairPilotCoefficient bar η x.1) (pairPilotCoefficient bar η x.2)
    (sameLabelKernel (regularGridCell hk))

def pairPilotNoiseKernel :
    Observation d × Observation d → ℝ :=
  pairNoiseFieldKernel (pairPilotCoefficient bar η x.1) (pairPilotCoefficient bar η x.2)
    (sameLabelKernel (regularGridCell hk))

def pairPilotScoreMean : ℝ :=
  PairUStatistic.fieldPairMean (μ := observationLaw θ) ((k : ℝ) ^ d)
    (pairPilotScoreKernel θ hk bar η) x

def pairPilotNoiseMean : ℝ :=
  PairUStatistic.fieldPairMean (μ := observationLaw θ) ((k : ℝ) ^ d)
    (pairPilotNoiseKernel hk bar η) x

include hθ

theorem pairPilotScoreMean_eq_half_pilotMean
    (hi : Integrable (pairPilotScoreKernel θ hk bar η x)
      ((observationLaw θ).prod (observationLaw θ))) :
    pairPilotScoreMean θ hk bar η x = (1 / 2) *
      PilotFields.pilotMean (M := regularPairDesignMeasure θ k hk) bar η
        (boundedPairRegressionOperator C θ) x := by
  rw [pairPilotScoreMean, PairUStatistic.fieldPairMean]
  change ((k : ℝ) ^ d / 2) * (∫ z, pairPilotScoreKernel θ hk bar η x z
    ∂(observationLaw θ).prod (observationLaw θ)) = _
  unfold pairPilotScoreKernel
  rw [pairScoreFieldKernel_mean C θ hθ (pairPilotCoefficient bar η x.1)
    (pairPilotCoefficient bar η x.2) (sameLabelKernel (regularGridCell hk)) hi]
  have hM := regularPairDesignMeasure_integral θ hθ hk (fun w =>
    ⟪pairPilotCoefficient bar η x.1 w,
      InnerProductSpace.rankOne ℝ (pairResponseVector (θ.regression w.1) (θ.regression w.2))
        (pairResponseVector (θ.regression w.1) (θ.regression w.2))
          (pairPilotCoefficient bar η x.2 w)⟫)
  rw [smul_eq_mul] at hM
  calc
    _ = (1 / 2) * ((k : ℝ) ^ d * ∫ w, sameLabelKernel (regularGridCell hk) w *
      ⟪pairPilotCoefficient bar η x.1 w,
        InnerProductSpace.rankOne ℝ (pairResponseVector (θ.regression w.1) (θ.regression w.2))
          (pairResponseVector (θ.regression w.1) (θ.regression w.2))
            (pairPilotCoefficient bar η x.2 w)⟫ ∂(designLaw θ).prod (designLaw θ)) := by ring
    _ = (1 / 2) * (∫ w, ⟪pairPilotCoefficient bar η x.1 w,
      InnerProductSpace.rankOne ℝ (pairResponseVector (θ.regression w.1) (θ.regression w.2))
        (pairResponseVector (θ.regression w.1) (θ.regression w.2))
          (pairPilotCoefficient bar η x.2 w)⟫ ∂regularPairDesignMeasure θ k hk) := by
      rw [hM]; rfl
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [boundedPairRegressionOperator_eq_ae hθ hk] with w hw
      simp only [PilotFields.pilotMean, pairPilotCoefficient, hw]

theorem pairPilotNoiseMean_eq_half_pilotMean
    (hi : Integrable (pairPilotNoiseKernel hk bar η x)
      ((observationLaw θ).prod (observationLaw θ))) :
    pairPilotNoiseMean θ hk bar η x = (1 / 2) *
      PilotFields.pilotMean (M := regularPairDesignMeasure θ k hk) bar η
        (fun _ => pairNoiseOperator) x := by
  rw [pairPilotNoiseMean, PairUStatistic.fieldPairMean]
  change ((k : ℝ) ^ d / 2) * (∫ z, pairPilotNoiseKernel hk bar η x z
    ∂(observationLaw θ).prod (observationLaw θ)) = _
  unfold pairPilotNoiseKernel
  rw [pairNoiseFieldKernel_mean C θ hθ hi]
  have hM := regularPairDesignMeasure_integral θ hθ hk (fun w =>
    ⟪pairPilotCoefficient bar η x.1 w, pairNoiseOperator (pairPilotCoefficient bar η x.2 w)⟫)
  simp only [smul_eq_mul, pairPilotCoefficient] at hM
  simp only [PilotFields.pilotMean, pairPilotCoefficient]
  linarith

end

section HalfMean
variable {W H : Type*} [MeasurableSpace W]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {μ : Measure Ω} {M : Measure W} [IsProbabilityMeasure μ] [IsFiniteMeasure M]

variable {bar : W → H} (hbarMeas : Measurable bar) (hbar : MemLp bar 2 M) {η : Ω → W → H}
  (hmη : Measurable (fun z : Ω × W => η z.1 z.2))
  (hη : MemLp (fun z : Ω × W => η z.1 z.2) 2 (μ.prod M))
  (hcenter : ∀ᵐ w ∂M, (∫ x, η x w ∂μ) = 0) {B : W → H →L[ℝ] H}
  (hmB : Measurable (fun z : W × H => B z.1 z.2)) {cB lam : ℝ} (hcB : 0 ≤ cB)
  (hlam : 0 ≤ lam) (hbound : ∀ w, ‖B w‖ ≤ cB) (hsym : ∀ w a b, ⟪a, B w b⟫ = ⟪B w a, b⟫)
  (htest : ∀ v : W → H, MemLp v 2 M →
      (∫ x, PilotFields.test (M := M) η v x ^ 2 ∂μ) ≤ lam * ∫ w, ‖v w‖ ^ 2 ∂M)
include hbarMeas hbar hmη hη hcenter hmB hcB hlam hbound hsym htest

theorem half_pilotMean_mean_eq :
    (∫ x, (1 / 2) * PilotFields.pilotMean (M := M) bar η B x ∂μ.prod μ) =
      (1 / 2) * ∫ w, ⟪bar w, B w (bar w)⟫ ∂M := by
  rw [integral_const_mul,
    PilotFields.pilotMean_mean_eq hbarMeas hbar hmη hη hcenter hmB hcB hlam hbound hsym htest]

theorem half_pilotMean_variance_transfer
    {G : Ω × Ω → ℝ}
    (he : G =ᵐ[μ.prod μ] fun x => (1 / 2) * PilotFields.pilotMean (M := M) bar η B x) :
    MemLp G 2 (μ.prod μ) ∧
      (∫ x, (G x - ∫ z, G z ∂μ.prod μ) ^ 2 ∂μ.prod μ) ≤
        (3 / 4) * lam * cB ^ 2 * (2 * (∫ w, ‖bar w‖ ^ 2 ∂M) +
          ∫ z : Ω × W, ‖η z.1 z.2‖ ^ 2 ∂μ.prod M) := by
  refine ⟨((PilotFields.pilotMean_memLp_two hbarMeas hbar hmη hη hmB
      hcB hlam hbound hsym htest).const_mul (1 / 2 : ℝ)).ae_eq he.symm, ?_⟩
  have hMean := integral_congr_ae he
  have hSq : (fun x => (G x - ∫ z, G z ∂μ.prod μ) ^ 2) =ᵐ[μ.prod μ]
      (fun x => ((1 / 2) * PilotFields.pilotMean (M := M) bar η B x -
        ∫ z, (1 / 2) * PilotFields.pilotMean (M := M) bar η B z ∂μ.prod μ) ^ 2) := by
    filter_upwards [he] with x hx
    simp [*]
  rw [integral_congr_ae hSq,
      half_pilotMean_mean_eq hbarMeas hbar hmη hη hcenter hmB hcB hlam hbound hsym htest]
  have he : (fun x => ((1 / 2) * PilotFields.pilotMean (M := M) bar η B x -
      (1 / 2) * ∫ w, ⟪bar w, B w (bar w)⟫ ∂M) ^ 2) =
      (fun x => (1 / 4) * (PilotFields.pilotMean (M := M) bar η B x -
        ∫ w, ⟪bar w, B w (bar w)⟫ ∂M) ^ 2) := by funext x; ring
  rw [he, integral_const_mul]
  have h := mul_le_mul_of_nonneg_left
    (PilotFields.pilotMean_centered_sq_le hbarMeas hbar hmη hη hmB hcB hlam hbound hsym htest)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  linarith

end HalfMean

theorem pairNoiseOperator_symmetric (a b : PairVector) :
    ⟪a, pairNoiseOperator b⟫ = ⟪pairNoiseOperator a, b⟫ := by
  rw [← real_inner_comm (pairNoiseOperator a) b, pairNoiseOperator_inner, pairNoiseOperator_inner]
  ring

theorem pairNoiseOperator_measurable_apply {W : Type*} [MeasurableSpace W] :
    Measurable (fun z : W × PairVector => pairNoiseOperator z.2) := by
  fun_prop

section ActualMean
variable {d : ℕ} {C : ModelConstants d} {θ : RegressionParameter d} (hθ : Admissible C θ)
variable {k : ℕ} {hk : 0 < k} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {bar : Covariate d × Covariate d → PairVector}
variable {η : Ω → Covariate d × Covariate d → PairVector}
include C hθ

variable (hbarMeas : Measurable bar) {R : ℝ}
  (hbarBound : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, ‖bar w‖ ≤ R)
  (hfirst : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, bar w 0 = 1)
  (hmη : Measurable (fun z : Ω × (Covariate d × Covariate d) => η z.1 z.2))
  (hη : MemLp (fun z : Ω × (Covariate d × Covariate d) => η z.1 z.2) 2
      (μ.prod (regularPairDesignMeasure θ k hk)))
  (hcenter : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, (∫ x, η x w ∂μ) = 0) {lam : ℝ}
  (hlam : 0 ≤ lam)
  (htest : ∀ v : (Covariate d × Covariate d) → PairVector,
      MemLp v 2 (regularPairDesignMeasure θ k hk) →
      (∫ x, PilotFields.test (M := regularPairDesignMeasure θ k hk) η v x ^ 2 ∂μ) ≤
        lam * ∫ w, ‖v w‖ ^ 2 ∂regularPairDesignMeasure θ k hk)
  (hi : ∀ᵐ x ∂μ.prod μ, Integrable (pairPilotNoiseKernel hk bar η x)
      ((observationLaw θ).prod (observationLaw θ)))
include hbarMeas hbarBound hmη hη hcenter hlam htest hi

theorem pairPilotNoiseMean_mean_eq :
    (∫ x, pairPilotNoiseMean θ hk bar η x ∂μ.prod μ) =
      (1 / 2) * ∫ w, (bar w 0) ^ 2 + (bar w 1) ^ 2 ∂regularPairDesignMeasure θ k hk := by
  let := regularPairDesignMeasure_isFinite θ hθ hk
  rw [integral_congr_ae (by
    filter_upwards [hi] with x hx
    exact pairPilotNoiseMean_eq_half_pilotMean θ hθ hk bar η x hx), half_pilotMean_mean_eq hbarMeas
    (MemLp.of_bound hbarMeas.aestronglyMeasurable R hbarBound) hmη hη hcenter
    pairNoiseOperator_measurable_apply (by norm_num : (0 : ℝ) ≤ 2) hlam
    (fun _ => pairNoiseOperator_norm_le) (fun _ => pairNoiseOperator_symmetric) htest]
  simp only [pairNoiseOperator_inner, pow_two]

include hfirst

end ActualMean

/-- Primitive measurable and moment conditions of the original two pilots.
No conditional mean, bias, variance, or statistical risk conclusion occurs
among these fields. -/
structure PairPilotMeanConditions {d : ℕ} (θ : RegressionParameter d) (k : ℕ) (hk : 0 < k)
    (μ : Measure Ω) (bar : Covariate d × Covariate d → PairVector)
    (η : Ω → Covariate d × Covariate d → PairVector) (R lam : ℝ) : Prop where
  barMeasurable : Measurable bar
  barBound : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, ‖bar w‖ ≤ R
  noiseMeasurable : Measurable (fun z : Ω × (Covariate d × Covariate d) => η z.1 z.2)
  noiseMemLp : MemLp (fun z : Ω × (Covariate d × Covariate d) => η z.1 z.2) 2
    (μ.prod (regularPairDesignMeasure θ k hk))
  noiseCentered : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, (∫ x, η x w ∂μ) = 0
  lamNonnegative : 0 ≤ lam
  linearTest : ∀ v : (Covariate d × Covariate d) → PairVector,
    MemLp v 2 (regularPairDesignMeasure θ k hk) →
    (∫ x, PilotFields.test (M := regularPairDesignMeasure θ k hk) η v x ^ 2 ∂μ) ≤
      lam * ∫ w, ‖v w‖ ^ 2 ∂regularPairDesignMeasure θ k hk
  scoreConditionalIntegrable : ∀ᵐ x ∂μ.prod μ, Integrable (pairPilotScoreKernel θ hk bar η x)
    ((observationLaw θ).prod (observationLaw θ))
  noiseConditionalIntegrable : ∀ᵐ x ∂μ.prod μ, Integrable (pairPilotNoiseKernel hk bar η x)
    ((observationLaw θ).prod (observationLaw θ))

section ConcreteBounds
variable {d : ℕ} {C : ModelConstants d} {θ : RegressionParameter d} (hθ : Admissible C θ)
variable {k : ℕ} {hk : 0 < k} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {bar : Covariate d × Covariate d → PairVector}
variable {η : Ω → Covariate d × Covariate d → PairVector} {R lam : ℝ}
variable (hp : PairPilotMeanConditions θ k hk μ bar η R lam)
include C hθ hp

theorem pairPilotScoreMean_mean_eq :
    (∫ x, pairPilotScoreMean θ hk bar η x ∂μ.prod μ) =
      (1 / 2) * ∫ w, ⟪bar w, boundedPairRegressionOperator C θ w (bar w)⟫
        ∂regularPairDesignMeasure θ k hk := by
  let := regularPairDesignMeasure_isFinite θ hθ hk
  rw [integral_congr_ae (by
    filter_upwards [hp.scoreConditionalIntegrable] with x hx
    exact pairPilotScoreMean_eq_half_pilotMean θ hθ hk bar η x hx)]
  exact half_pilotMean_mean_eq hp.barMeasurable
    (MemLp.of_bound hp.barMeasurable.aestronglyMeasurable R hp.barBound) hp.noiseMeasurable hp.noiseMemLp hp.noiseCentered
    (boundedPairRegressionOperator_measurable_apply hθ) (by positivity) hp.lamNonnegative
    (boundedPairRegressionOperator_norm_le) (boundedPairRegressionOperator_symmetric) hp.linearTest

theorem pairPilotNoiseMean_denominator_lower
    (hfirst : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, bar w 0 = 1) :
    (1 / 2 : ℝ) ≤ ∫ x, pairPilotNoiseMean θ hk bar η x ∂μ.prod μ :=
  by
    let := regularPairDesignMeasure_isFinite θ hθ hk
    have hbar : MemLp bar 2 (regularPairDesignMeasure θ k hk) :=
      MemLp.of_bound hp.barMeasurable.aestronglyMeasurable R hp.barBound
    have hInt := PilotFields.inner_integrable hbar
      (PilotFields.operatorField_memLp pairNoiseOperator_measurable_apply
        (fun _ => pairNoiseOperator_norm_le) hp.barMeasurable hbar)
    have hLow : (regularPairDesignMeasure θ k hk).real univ ≤
        ∫ w, ⟪bar w, pairNoiseOperator (bar w)⟫ ∂regularPairDesignMeasure θ k hk := by
      simpa only [integral_const, smul_eq_mul, mul_one] using integral_mono_ae (integrable_const (1 : ℝ)) hInt (by
          filter_upwards [hfirst] with w hw
          rw [pairNoiseOperator_inner, hw]
          nlinarith)
    rw [pairPilotNoiseMean_mean_eq hθ hp.barMeasurable hp.barBound hp.noiseMeasurable
      hp.noiseMemLp hp.noiseCentered hp.lamNonnegative hp.linearTest hp.noiseConditionalIntegrable]
    have hEq : (∫ w, (bar w 0) ^ 2 + (bar w 1) ^ 2 ∂regularPairDesignMeasure θ k hk) =
        ∫ w, ⟪bar w, pairNoiseOperator (bar w)⟫ ∂regularPairDesignMeasure θ k hk := by
      simp only [pairNoiseOperator_inner, pow_two]
    rw [hEq]
    linarith [(regularPairDesignMeasure_mass_bounds θ hθ hk).1]

/-- Genuine L² integrability and variance of the actual numerator score mean.
The universal pilot tests provide the variance; no fourth pilot moment is used. -/
theorem pairPilotScoreMean_variance_le :
    MemLp (pairPilotScoreMean θ hk bar η) 2 (μ.prod μ) ∧
      (∫ x, (pairPilotScoreMean θ hk bar η x -
        ∫ z, pairPilotScoreMean θ hk bar η z ∂μ.prod μ) ^ 2 ∂μ.prod μ) ≤
      (3 / 4) * lam * (2 * C.holderBound ^ 2 + 1) ^ 2 *
        (2 * (∫ w, ‖bar w‖ ^ 2 ∂regularPairDesignMeasure θ k hk) +
          ∫ z : Ω × (Covariate d × Covariate d), ‖η z.1 z.2‖ ^ 2
            ∂μ.prod (regularPairDesignMeasure θ k hk)) := by
  let := regularPairDesignMeasure_isFinite θ hθ hk
  have hbar : MemLp bar 2 (regularPairDesignMeasure θ k hk) :=
    MemLp.of_bound hp.barMeasurable.aestronglyMeasurable R hp.barBound
  apply half_pilotMean_variance_transfer hp.barMeasurable hbar hp.noiseMeasurable hp.noiseMemLp
    hp.noiseCentered
    (boundedPairRegressionOperator_measurable_apply hθ) (by positivity) hp.lamNonnegative
    (boundedPairRegressionOperator_norm_le) (boundedPairRegressionOperator_symmetric)
    hp.linearTest
  filter_upwards [hp.scoreConditionalIntegrable] with x hx
  exact pairPilotScoreMean_eq_half_pilotMean θ hθ hk bar η x hx

theorem pairPilotNoiseMean_variance_le :
    MemLp (pairPilotNoiseMean θ hk bar η) 2 (μ.prod μ) ∧
      (∫ x, (pairPilotNoiseMean θ hk bar η x -
        ∫ z, pairPilotNoiseMean θ hk bar η z ∂μ.prod μ) ^ 2 ∂μ.prod μ) ≤
      3 * lam * (2 * (∫ w, ‖bar w‖ ^ 2 ∂regularPairDesignMeasure θ k hk) +
        ∫ z : Ω × (Covariate d × Covariate d), ‖η z.1 z.2‖ ^ 2
          ∂μ.prod (regularPairDesignMeasure θ k hk)) := by
  let := regularPairDesignMeasure_isFinite θ hθ hk
  obtain ⟨hL2, hVar⟩ := half_pilotMean_variance_transfer hp.barMeasurable
    (MemLp.of_bound hp.barMeasurable.aestronglyMeasurable R hp.barBound)
    hp.noiseMeasurable hp.noiseMemLp hp.noiseCentered pairNoiseOperator_measurable_apply
    (by norm_num : (0 : ℝ) ≤ 2) hp.lamNonnegative (fun _ => pairNoiseOperator_norm_le)
    (fun _ => pairNoiseOperator_symmetric) hp.linearTest (by
      filter_upwards [hp.noiseConditionalIntegrable] with x hx
      exact pairPilotNoiseMean_eq_half_pilotMean θ hθ hk bar η x hx)
  grind

/-- The squared deterministic residual bounds the absolute actual score
mean, with no bias assumption on the pilot law. -/
theorem pairPilotScoreMean_abs_bias_le {b : ℝ}
    (hresidual : ∀ᵐ w ∂regularPairDesignMeasure θ k hk,
      |⟪bar w, pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤ b) :
    |∫ x, pairPilotScoreMean θ hk bar η x ∂μ.prod μ| ≤
      (C.densityUpper / 2) * b ^ 2 := by
  have pairPilotScoreMean_mean_nonneg :
      0 ≤ ∫ x, pairPilotScoreMean θ hk bar η x ∂μ.prod μ := by
    rw [pairPilotScoreMean_mean_eq hθ hp]
    apply mul_nonneg (by norm_num)
    apply integral_nonneg
    intro w
    change 0 ≤ ⟪bar w, InnerProductSpace.rankOne ℝ
      (pairResponseVector (boundedRegression C θ w.1) (boundedRegression C θ w.2))
      (pairResponseVector (boundedRegression C θ w.1) (boundedRegression C θ w.2)) (bar w)⟫
    rw [InnerProductSpace.inner_right_rankOne_apply,
      real_inner_comm (bar w)
        (pairResponseVector (boundedRegression C θ w.1) (boundedRegression C θ w.2))]
    exact mul_self_nonneg _
  rw [abs_of_nonneg pairPilotScoreMean_mean_nonneg]
  let := regularPairDesignMeasure_isFinite θ hθ hk
  have hbar : MemLp bar 2 (regularPairDesignMeasure θ k hk) :=
    MemLp.of_bound hp.barMeasurable.aestronglyMeasurable R hp.barBound
  have hInt := PilotFields.inner_integrable hbar
    (PilotFields.operatorField_memLp (boundedPairRegressionOperator_measurable_apply hθ)
      (boundedPairRegressionOperator_norm_le) hp.barMeasurable hbar)
  have hPoint : (fun w => ⟪bar w, boundedPairRegressionOperator C θ w (bar w)⟫) ≤ᵐ[regularPairDesignMeasure θ k hk]
      (fun _ => b ^ 2) := by
    filter_upwards [boundedPairRegressionOperator_eq_ae hθ hk, hresidual] with w hw hr
    rw [hw, InnerProductSpace.inner_right_rankOne_apply,
      real_inner_comm (bar w) (pairResponseVector (θ.regression w.1) (θ.regression w.2))]
    have hSq := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs] at hSq
    linarith
  have hUpper := integral_mono_ae hInt (integrable_const (b ^ 2)) hPoint
  simp only [integral_const, smul_eq_mul] at hUpper
  rw [pairPilotScoreMean_mean_eq hθ hp]
  apply le_trans (mul_le_mul_of_nonneg_left hUpper (by norm_num))
  apply LE.le.trans_eq (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (regularPairDesignMeasure_mass_bounds θ hθ hk).2 (sq_nonneg b))
    (by norm_num))
  ring

end ConcreteBounds
end

section
/-! Localized fourth-moment control of the actual response operators. -/

attribute [local instance] Classical.propDecidable

section Partition
variable {E I : Type*} [MeasurableSpace E] [Fintype I] [MeasurableSpace I]
  [MeasurableSingletonClass I] [MeasurableEq I]
variable {μ : Measure E} [IsProbabilityMeasure μ]
  (label : E → I) (hlabel : Measurable label)
  (r : E → ℝ) (hmr : Measurable r)
include hlabel hmr

variable (V B4 : ℝ) (hr4 : Integrable (fun x => r x ^ 4) μ)

def localizedResponseOperatorEnergy (z : E × E) : ℝ :=
  sameLabelKernel label z * ‖pairScoreOperator V (r z.1) (r z.2)‖ ^ 2

include hr4

theorem localizedResponseOperatorEnergy_integrable :
    Integrable (localizedResponseOperatorEnergy label r V) (μ.prod μ) := by
  let G := labelLocalizedKernel label (fun x => r x ^ 4)
  have hG := labelLocalizedKernel_integrable label hlabel hr4
  have hi : Integrable (fun z : E × E =>
      6 * G z + 6 * G z.swap + (6 + 8 * V ^ 2) * sameLabelKernel label z) (μ.prod μ) :=
    ((hG.const_mul 6).add ((integrable_swap_iff.mpr hG).const_mul 6)).add (((sameLabelKernel_memLp μ hlabel).integrable (by norm_num)).const_mul _)
  have hm : Measurable (localizedResponseOperatorEnergy label r V) := by
    apply (sameLabelKernel_measurable hlabel).mul
    exact (((show Continuous (fun z : ℝ × ℝ => pairScoreOperator V z.1 z.2) from ((InnerProductSpace.rankOne ℝ).continuous.comp
  pairResponseVector_continuous).clm_apply
      pairResponseVector_continuous |>.sub continuous_const).measurable.comp
      ((hmr.comp measurable_fst).prodMk (hmr.comp measurable_snd))).norm.pow_const 2)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (by unfold sameLabelKernel; positivity) (sq_nonneg _))]
  by_cases he : label z.1 = label z.2
  · have hb := pairScoreOperator_norm_sq_le V (r z.1) (r z.2)
    simpa only [localizedResponseOperatorEnergy, sameLabelKernel, he, if_pos,
      labelLocalizedKernel, G, Prod.fst_swap, Prod.snd_swap, eq_comm, one_mul, mul_one] using
      (show ‖pairScoreOperator V (r z.1) (r z.2)‖ ^ 2 ≤
        6 * r z.2 ^ 4 + 6 * r z.1 ^ 4 + (6 + 8 * V ^ 2) by linarith)
  · simp [localizedResponseOperatorEnergy, sameLabelKernel, labelLocalizedKernel, G,
      he, Ne.symm he]

theorem localizedResponseOperatorEnergy_integral_le
    (hloc : ∀ i : I, (∫ x, (label ⁻¹' {i}).indicator (fun x => r x ^ 4) x ∂μ) ≤
      B4 * μ.real (label ⁻¹' {i})) :
    (∫ z, localizedResponseOperatorEnergy label r V z ∂μ.prod μ) ≤
      (12 * B4 + 6 + 8 * V ^ 2) * ∑ i : I, μ.real (label ⁻¹' {i}) ^ 2 := by
  let G := labelLocalizedKernel label (fun x => r x ^ 4)
  have hG := labelLocalizedKernel_integrable label hlabel hr4
  have hGs : Integrable (fun z : E × E => G z.swap) (μ.prod μ) :=
    integrable_swap_iff.mpr hG
  have hq := (sameLabelKernel_memLp μ hlabel).integrable (by norm_num)
  have hupper := labelLocalizedKernel_integral_le label hlabel hr4 hloc
  have hb : (∫ z, localizedResponseOperatorEnergy label r V z ∂μ.prod μ) ≤
      ∫ z : E × E, 6 * G z + 6 * G z.swap +
        (6 + 8 * V ^ 2) * sameLabelKernel label z ∂μ.prod μ := by
    apply integral_mono (localizedResponseOperatorEnergy_integrable label hlabel r hmr V hr4)
      (((hG.const_mul 6).add (hGs.const_mul 6)).add (hq.const_mul _))
    intro z
    simp only [Pi.add_apply, Pi.mul_apply]
    by_cases he : label z.1 = label z.2
    · simp only [localizedResponseOperatorEnergy, sameLabelKernel, he, if_pos,
        labelLocalizedKernel, G, Prod.fst_swap, Prod.snd_swap, eq_comm, one_mul]
      nlinarith [pairScoreOperator_norm_sq_le V (r z.1) (r z.2)]
    · simp [localizedResponseOperatorEnergy, sameLabelKernel, labelLocalizedKernel, G,
        he, Ne.symm he]
  have ha := integral_add ((hG.const_mul 6).add (hGs.const_mul 6)) (hq.const_mul (6 + 8 * V ^ 2))
  have ha' := integral_add (hG.const_mul 6) (hGs.const_mul 6)
  simp only [Pi.add_apply, Pi.mul_apply] at ha ha'
  rw [ha, ha', integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_swap G, sameLabelKernel_integral hlabel] at hb
  linarith

end Partition

variable {d : ℕ} (C : ModelConstants d) {θ : RegressionParameter d} (hθ : Admissible C θ)
  {k : ℕ} {hk : 0 < k}

def responseOperatorEnergyBound : ℝ :=
  12 * responseFourthBound C + 6 + 8 * C.varianceUpper ^ 2

theorem responseOperatorEnergyBound_pos :
    0 < responseOperatorEnergyBound C := by
  have h4 := responseFourthBound_pos C
  unfold responseOperatorEnergyBound
  positivity

include hθ

theorem regularResponseOperatorEnergy_integrable :
    Integrable (localizedResponseOperatorEnergy (regularObservationLabel hk)
      Prod.snd θ.variance) ((observationLaw θ).prod (observationLaw θ)) := by
  let := observationLaw_isProbability C θ hθ
  exact localizedResponseOperatorEnergy_integrable _
    (regularObservationLabel_measurable) Prod.snd measurable_snd θ.variance
      (observationLaw_response_fourth_integrable hθ)

theorem regularResponseOperatorEnergy_le :
    (∫ z, localizedResponseOperatorEnergy (regularObservationLabel hk)
      Prod.snd θ.variance z ∂(observationLaw θ).prod (observationLaw θ)) ≤
      responseOperatorEnergyBound C * (C.densityUpper / (k : ℝ) ^ d) := by
  let := observationLaw_isProbability C θ hθ
  have hb := localizedResponseOperatorEnergy_integral_le _
    (@regularObservationLabel_measurable _ k hk) Prod.snd measurable_snd θ.variance
    (responseFourthBound C) (observationLaw_response_fourth_integrable hθ) (by
      intro i
      rw [regularObservationLabel_mass hθ, regularObservationLabel_fiber]
      exact observationLaw_localized_fourth_integral_le hθ
        ((measurableSet_singleton i).preimage (regular_grid_cell_measurable hk)))
  simp_rw [regularObservationLabel_mass hθ] at hb
  have hV0 := C.varianceLower_pos.le.trans hθ.2.2.2.2.2.1
  have hVup := hθ.2.2.2.2.2.2.1
  have hmass : 0 ≤ regularGridCollisionMass θ hk := by
    unfold regularGridCollisionMass
    positivity
  change _ ≤ (12 * responseFourthBound C + 6 + 8 * θ.variance ^ 2) *
    regularGridCollisionMass θ hk at hb
  apply hb.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (regularGridCollisionMass_upper hθ hk)
    (responseOperatorEnergyBound_pos C).le)
  apply mul_le_mul_of_nonneg_right _ hmass
  unfold responseOperatorEnergyBound
  nlinarith
end

/-! Genuine L² and second-moment bounds for the original model's random
pair-score kernel, using independent pilot second moments only. -/

section
variable {Ω : Type*} {d : ℕ} {C : ModelConstants d} (θ : RegressionParameter d) {k : ℕ}
  (hk : 0 < k) (c : Ω → Covariate d × Covariate d → PairVector) (p : Ω × Ω)
  (z : Observation d × Observation d)

def pairCovariates : Covariate d × Covariate d :=
  (z.1.1, z.2.1)

theorem observationPair_covariates_measurePreserving
    (hθ : Admissible C θ) :
    MeasurePreserving pairCovariates ((observationLaw θ).prod (observationLaw θ))
      ((designLaw θ).prod (designLaw θ)) := by
  let := observationLaw_isProbability C θ hθ
  exact (observationLaw_fst_measurePreserving hθ).prod
    (observationLaw_fst_measurePreserving hθ)

def rawModelPairScore : ℝ :=
  sameLabelKernel (regularObservationLabel hk) z *
    ⟪c p.1 (pairCovariates z), pairScoreOperator θ.variance z.1.2 z.2.2
      (c p.2 (pairCovariates z))⟫

end

section
variable {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π] {d : ℕ}
  {C : ModelConstants d} {θ : RegressionParameter d} (hθ : Admissible C θ) {k : ℕ}
  (hk : 0 < k) {c : Ω → Covariate d × Covariate d → PairVector}
  (hmc : Measurable (fun z : Ω × (Covariate d × Covariate d) => c z.1 z.2))
  (hc : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell hk) w ≠ 0 → MemLp (fun x => c x w) 2 π) {L : ℝ}
  (hL : 0 ≤ L)
  (hE : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell hk) w ≠ 0 → (∫ x, ‖c x w‖ ^ 2 ∂π) ≤ L)

theorem observationPairScoreOperator_measurable_apply {V : ℝ} :
    Measurable (fun z : (Observation d × Observation d) × PairVector =>
      pairScoreOperator V z.1.1.2 z.1.2.2 z.2) := by
  have hv : Continuous (fun z : (Observation d × Observation d) × PairVector =>
      pairResponseVector z.1.1.2 z.1.2.2) :=
    pairResponseVector_continuous.comp
      (continuous_fst.fst.snd.prodMk continuous_fst.snd.snd)
  have hi : Continuous (fun z : (Observation d × Observation d) × PairVector =>
      ⟪pairResponseVector z.1.1.2 z.1.2.2, z.2⟫) := hv.inner continuous_snd
  have hs : Continuous (fun z : (Observation d × Observation d) × PairVector =>
      ⟪pairResponseVector z.1.1.2 z.1.2.2, z.2⟫ • pairResponseVector z.1.1.2 z.1.2.2) := hi.smul hv
  simpa only [pairScoreOperator, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    InnerProductSpace.rankOne_apply, starRingEnd_apply, star_trivial,
    Pi.sub_def, Pi.smul_def, Function.comp_def] using
    (hs.sub ((pairNoiseOperator.continuous.comp continuous_snd).const_smul V)).measurable

include hmc

theorem pilotOnObservations_measurable :
    Measurable (fun z : Ω × (Observation d × Observation d) => c z.1 (pairCovariates z.2)) :=
  hmc.comp (measurable_fst.prodMk ((show Measurable (pairCovariates (d := d)) from measurable_fst.fst.prodMk measurable_snd.fst).comp measurable_snd))

theorem rawModelPairScore_measurable :
    Measurable (fun z : (Ω × Ω) × (Observation d × Observation d) => rawModelPairScore θ hk c z.1 z.2) := PilotFields.maskedPilotKernel_measurable
    (c := fun x z => c x (pairCovariates z))
    (A := fun z : Observation d × Observation d => pairScoreOperator θ.variance z.1.2 z.2.2)
    (q := sameLabelKernel (regularObservationLabel (d := d) hk))
    (pilotOnObservations_measurable hmc)
    (observationPairScoreOperator_measurable_apply (d := d))
    (sameLabelKernel_measurable
      (regularObservationLabel_measurable (d := d)))

include hθ hc hL hE

/-! The same actual-law pilot-energy argument for the pair denominator. -/

omit hmc hc hL hE

theorem observationPairNoiseOperator_energy_integrable :
    Integrable (fun z : Observation d × Observation d =>
      sameLabelKernel (regularObservationLabel hk) z * ‖pairNoiseOperator‖ ^ 2)
      ((observationLaw θ).prod (observationLaw θ)) := by
  let := observationLaw_isProbability C θ hθ
  exact ((sameLabelKernel_memLp (observationLaw θ)
    (regularObservationLabel_measurable)).integrable (by norm_num)).mul_const _

theorem observationPairNoiseOperator_energy_le :
    (∫ z : Observation d × Observation d,
      sameLabelKernel (regularObservationLabel hk) z * ‖pairNoiseOperator‖ ^ 2
      ∂(observationLaw θ).prod (observationLaw θ)) ≤ 4 * (C.densityUpper / (k : ℝ) ^ d) := by
  let := observationLaw_isProbability C θ hθ
  rw [integral_mul_const, sameLabelKernel_integral
    (regularObservationLabel_measurable)]
  simp_rw [regularObservationLabel_mass hθ]
  change regularGridCollisionMass θ hk * ‖pairNoiseOperator‖ ^ 2 ≤ _
  have hq : 0 ≤ regularGridCollisionMass θ hk := by
    unfold regularGridCollisionMass
    positivity
  have hN : ‖pairNoiseOperator‖ ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) pairNoiseOperator_norm_le 2
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left hN hq)
  have h := regularGridCollisionMass_upper hθ hk; linarith

def rawModelPairNoise {Ω : Type*} {d : ℕ} {k : ℕ} (hk : 0 < k)
    (c : Ω → Covariate d × Covariate d → PairVector)
    (p : Ω × Ω) (z : Observation d × Observation d) : ℝ :=
  sameLabelKernel (regularObservationLabel hk) z *
    ⟪c p.1 (pairCovariates z), pairNoiseOperator (c p.2 (pairCovariates z))⟫

omit hθ
include hmc

theorem rawModelPairNoise_measurable :
    Measurable (fun z : (Ω × Ω) × (Observation d × Observation d) => rawModelPairNoise hk c z.1 z.2) := PilotFields.maskedPilotKernel_measurable
    (c := fun x z => c x (pairCovariates z))
    (A := fun _ : Observation d × Observation d => pairNoiseOperator)
    (q := sameLabelKernel (regularObservationLabel (d := d) hk))
    (pilotOnObservations_measurable hmc)
    (pairNoiseOperator.continuous.measurable.comp measurable_snd)
    (sameLabelKernel_measurable
      (regularObservationLabel_measurable (d := d)))

include hθ hc hL hE

end

section
/-! Primitive assumptions and their actual-law consequences for the paper's
independent pilots. The conditions contain no pair-risk conclusion. -/

theorem regularPairDesignMeasure_ae_of_supported {d : ℕ}
    {θ : RegressionParameter d} {k : ℕ} {hk : 0 < k}
    {P : Covariate d × Covariate d → Prop}
    (hp : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell hk) w ≠ 0 → P w) :
    ∀ᵐ w ∂regularPairDesignMeasure θ k hk, P w := by
  change ∀ᵐ w ∂ENNReal.ofReal ((k : ℝ) ^ d) •
    ((designLaw θ).prod (designLaw θ)).restrict
      {z | regularGridCell hk z.1 = regularGridCell hk z.2}, P w
  apply Measure.ae_smul_measure
  apply (ae_restrict_iff' (measurableSet_eq_fun
    ((regular_grid_cell_measurable hk).comp measurable_fst)
    ((regular_grid_cell_measurable hk).comp measurable_snd))).2
  filter_upwards [hp] with w hw hs
  apply hw
  have hs' : regularGridCell hk w.1 = regularGridCell hk w.2 := hs
  simp [sameLabelKernel, hs']

structure PairPilotAssumptions {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (θ : RegressionParameter d) (k : ℕ) (hk : 0 < k) (μ : Measure Ω)
    (bar : Covariate d × Covariate d → PairVector)
    (η : Ω → Covariate d × Covariate d → PairVector) (Cp W lam : ℝ) : Prop where
  constantNonnegative : 0 ≤ Cp
  budgetNonnegative : 0 ≤ W
  barMeasurable : Measurable bar
  noiseMeasurable : Measurable (fun z : Ω × (Covariate d × Covariate d) => η z.1 z.2)
  barBound : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
    sameLabelKernel (regularGridCell hk) w ≠ 0 → ‖bar w‖ ≤ Cp
  noiseSection : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
    sameLabelKernel (regularGridCell hk) w ≠ 0 → MemLp (fun x => η x w) 2 μ
  noiseEnergy : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
    sameLabelKernel (regularGridCell hk) w ≠ 0 → (∫ x, ‖η x w‖ ^ 2 ∂μ) ≤ Cp * W
  noiseCentered : ∀ᵐ w ∂regularPairDesignMeasure θ k hk, (∫ x, η x w ∂μ) = 0
  lamNonnegative : 0 ≤ lam
  linearTest : ∀ v : (Covariate d × Covariate d) → PairVector,
    MemLp v 2 (regularPairDesignMeasure θ k hk) →
    (∫ x, PilotFields.test (M := regularPairDesignMeasure θ k hk) η v x ^ 2 ∂μ) ≤
      lam * ∫ w, ‖v w‖ ^ 2 ∂regularPairDesignMeasure θ k hk

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ} {C : ModelConstants d} {θ : RegressionParameter d} (hθ : Admissible C θ)
variable {k : ℕ} {hk : 0 < k}
variable {bar : Covariate d × Covariate d → PairVector}
variable {η : Ω → Covariate d × Covariate d → PairVector} {Cp W lam : ℝ}
variable (hp : PairPilotAssumptions θ k hk μ bar η Cp W lam)
include hp

theorem pairPilotCoefficient_measurable :
    Measurable (fun z : Ω × (Covariate d × Covariate d) => pairPilotCoefficient bar η z.1 z.2) :=
  (hp.barMeasurable.comp measurable_snd).add hp.noiseMeasurable

theorem pairPilotCoefficient_sections :
    ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell hk) w ≠ 0 →
        MemLp (fun x => pairPilotCoefficient bar η x w) 2 μ := by
  filter_upwards [hp.noiseSection] with w hw hs
  exact PilotFields.pilot_coefficient_memLp_two (hw hs)

theorem pairPilotCoefficient_energy :
    ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
      sameLabelKernel (regularGridCell hk) w ≠ 0 →
        (∫ x, ‖pairPilotCoefficient bar η x w‖ ^ 2 ∂μ) ≤ 2 * Cp ^ 2 + 2 * Cp * W := by
  filter_upwards [hp.noiseSection, hp.barBound, hp.noiseEnergy] with w hs hb he hq
  simpa only [pairPilotCoefficient, mul_assoc] using
    PilotFields.pilot_coefficient_second_moment_le (hs hq)
      hp.constantNonnegative (hb hq) (he hq)

include C hθ

theorem pairPilotScoreKernel_memLp :
    MemLp (fun z : (Ω × Ω) × (Observation d × Observation d) =>
      pairPilotScoreKernel θ hk bar η z.1 z.2) 2
      ((μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ))) := by
        let := observationLaw_isProbability C θ hθ
        have hmp := observationPair_covariates_measurePreserving θ hθ
        apply PilotFields.maskedPilotKernel_memLp_of_supported_sections
          (μ := μ) (ν := (observationLaw θ).prod (observationLaw θ))
          (c := fun x z => (pairPilotCoefficient bar η) x (pairCovariates z))
          (A := fun z : Observation d × Observation d => pairScoreOperator θ.variance z.1.2 z.2.2)
          (q := sameLabelKernel (regularObservationLabel (d := d) hk))
          (pilotOnObservations_measurable (pairPilotCoefficient_measurable hp))
          (observationPairScoreOperator_measurable_apply (d := d))
          (sameLabelKernel_measurable
            (regularObservationLabel_measurable (d := d)))
        · intro z
          unfold sameLabelKernel
          split_ifs <;> norm_num
        · exact regularResponseOperatorEnergy_integrable C hθ
        · exact hmp.quasiMeasurePreserving.ae (pairPilotCoefficient_sections hp)
        · exact (by nlinarith [hp.constantNonnegative, hp.budgetNonnegative,
            mul_nonneg hp.constantNonnegative hp.budgetNonnegative] : 0 ≤ 2 * Cp ^ 2 + 2 * Cp * W)
        · exact hmp.quasiMeasurePreserving.ae (pairPilotCoefficient_energy hp)

theorem pairPilotNoiseKernel_memLp :
    MemLp (fun z : (Ω × Ω) × (Observation d × Observation d) =>
      pairPilotNoiseKernel hk bar η z.1 z.2) 2
      ((μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ))) := by
        let := observationLaw_isProbability C θ hθ
        have hmp := observationPair_covariates_measurePreserving θ hθ
        apply PilotFields.maskedPilotKernel_memLp_of_supported_sections
          (μ := μ) (ν := (observationLaw θ).prod (observationLaw θ))
          (c := fun x z => (pairPilotCoefficient bar η) x (pairCovariates z))
          (A := fun _ : Observation d × Observation d => pairNoiseOperator)
          (q := sameLabelKernel (regularObservationLabel (d := d) hk))
          (pilotOnObservations_measurable (pairPilotCoefficient_measurable hp))
          (pairNoiseOperator.continuous.measurable.comp measurable_snd)
          (sameLabelKernel_measurable
            (regularObservationLabel_measurable (d := d)))
        · intro z
          unfold sameLabelKernel
          split_ifs <;> norm_num
        · exact observationPairNoiseOperator_energy_integrable hθ hk
        · exact hmp.quasiMeasurePreserving.ae (pairPilotCoefficient_sections hp)
        · exact (by nlinarith [hp.constantNonnegative, hp.budgetNonnegative,
            mul_nonneg hp.constantNonnegative hp.budgetNonnegative] : 0 ≤ 2 * Cp ^ 2 + 2 * Cp * W)
        · exact hmp.quasiMeasurePreserving.ae (pairPilotCoefficient_energy hp)

theorem pairPilotAssumptions_meanConditions :
    PairPilotMeanConditions θ k hk μ bar η Cp lam := by
  let := regularPairDesignMeasure_isFinite θ hθ hk
  let := observationLaw_isProbability C θ hθ
  have hs := regularPairDesignMeasure_ae_of_supported hp.noiseSection
  refine ⟨hp.barMeasurable, regularPairDesignMeasure_ae_of_supported hp.barBound,
    hp.noiseMeasurable, ?_, hp.noiseCentered, hp.lamNonnegative, hp.linearTest, ?_, ?_⟩
  · exact PilotFields.memLp_joint_of_uniform_section_energy hp.noiseMeasurable hs
      (mul_nonneg hp.constantNonnegative hp.budgetNonnegative)
        (regularPairDesignMeasure_ae_of_supported hp.noiseEnergy)
  · exact ((pairPilotScoreKernel_memLp hθ hp).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).prod_right_ae
  · exact ((pairPilotNoiseKernel_memLp hθ hp).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).prod_right_ae

theorem pairPilotScoreKernel_energy_le :
    (∫ z : (Ω × Ω) × (Observation d × Observation d),
      pairPilotScoreKernel θ hk bar η z.1 z.2 ^ 2
      ∂(μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ))) ≤
      (2 * Cp ^ 2 + 2 * Cp * W) ^ 2 *
        (responseOperatorEnergyBound C * (C.densityUpper / (k : ℝ) ^ d)) := by
          let := observationLaw_isProbability C θ hθ
          have hmp := observationPair_covariates_measurePreserving θ hθ
          have he := PilotFields.maskedPilotKernel_energy_le_of_supported_sections
            (μ := μ) (ν := (observationLaw θ).prod (observationLaw θ))
            (c := fun x z => (pairPilotCoefficient bar η) x (pairCovariates z))
            (A := fun z : Observation d × Observation d => pairScoreOperator θ.variance z.1.2 z.2.2)
            (q := sameLabelKernel (regularObservationLabel (d := d) hk))
            (pilotOnObservations_measurable (pairPilotCoefficient_measurable hp))
            (observationPairScoreOperator_measurable_apply (d := d))
            (sameLabelKernel_measurable
              (regularObservationLabel_measurable (d := d)))
            (fun z => by unfold sameLabelKernel; split_ifs <;> norm_num)
            (regularResponseOperatorEnergy_integrable C hθ)
            (hmp.quasiMeasurePreserving.ae (pairPilotCoefficient_sections hp))
              (by nlinarith [hp.constantNonnegative, hp.budgetNonnegative,
                mul_nonneg hp.constantNonnegative hp.budgetNonnegative]) (hmp.quasiMeasurePreserving.ae
                  (pairPilotCoefficient_energy hp))
          exact he.trans (mul_le_mul_of_nonneg_left (regularResponseOperatorEnergy_le C hθ)
            (sq_nonneg ((2 * (Cp ^ 2)) + ((2 * Cp) * W))))

theorem pairPilotNoiseKernel_energy_le :
    (∫ z : (Ω × Ω) × (Observation d × Observation d),
      pairPilotNoiseKernel hk bar η z.1 z.2 ^ 2
      ∂(μ.prod μ).prod ((observationLaw θ).prod (observationLaw θ))) ≤
      (2 * Cp ^ 2 + 2 * Cp * W) ^ 2 * (4 * (C.densityUpper / (k : ℝ) ^ d)) := by
        let := observationLaw_isProbability C θ hθ
        have hmp := observationPair_covariates_measurePreserving θ hθ
        have he := PilotFields.maskedPilotKernel_energy_le_of_supported_sections
          (μ := μ) (ν := (observationLaw θ).prod (observationLaw θ))
          (c := fun x z => (pairPilotCoefficient bar η) x (pairCovariates z))
          (A := fun _ : Observation d × Observation d => pairNoiseOperator)
          (q := sameLabelKernel (regularObservationLabel (d := d) hk))
          (pilotOnObservations_measurable (pairPilotCoefficient_measurable hp))
          (pairNoiseOperator.continuous.measurable.comp measurable_snd)
          (sameLabelKernel_measurable
            (regularObservationLabel_measurable (d := d)))
          (fun z => by unfold sameLabelKernel; split_ifs <;> norm_num)
          (observationPairNoiseOperator_energy_integrable hθ hk)
          (hmp.quasiMeasurePreserving.ae (pairPilotCoefficient_sections hp))
            (by nlinarith [hp.constantNonnegative, hp.budgetNonnegative,
              mul_nonneg hp.constantNonnegative hp.budgetNonnegative]) (hmp.quasiMeasurePreserving.ae
                (pairPilotCoefficient_energy hp))
        exact he.trans (mul_le_mul_of_nonneg_left (observationPairNoiseOperator_energy_le hθ hk)
          (sq_nonneg ((2 * (Cp ^ 2)) + ((2 * Cp) * W))))

end
end

section
/-! Honest assembly of the two scalar pilot fluctuations into the original
three-coordinate coefficient fluctuation. -/

section
variable (a b : ℝ)

def twoScalarPilotVector : PairVector :=
  (a - b) • pairCoordinateVector 1 - a • pairCoordinateVector 2

theorem twoScalarPilotVector_coordinates :
    twoScalarPilotVector a b = WithLp.toLp 2 ![0, a - b, -a] := by
  ext i
  fin_cases i <;> simp [twoScalarPilotVector, pairCoordinateVector]

theorem twoScalarPilotVector_norm_sq :
    ‖twoScalarPilotVector a b‖ ^ 2 = (a - b) ^ 2 + a ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, twoScalarPilotVector_coordinates]
  simp [Fin.sum_univ_succ]

theorem twoScalarPilotVector_norm_sq_le :
    ‖twoScalarPilotVector a b‖ ^ 2 ≤ 3 * a ^ 2 + 2 * b ^ 2 := by
  rw [twoScalarPilotVector_norm_sq]
  nlinarith only [sq_nonneg (a + b)]

theorem twoScalarPilotVector_inner (v : PairVector) :
    ⟪twoScalarPilotVector a b, v⟫ = (v 1 - v 2) * a - v 1 * b := by
  rw [twoScalarPilotVector_coordinates]
  simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ]
  ring

end

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {a b : Ω → ℝ}

theorem twoScalarPilotVector_aestronglyMeasurable
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun x => twoScalarPilotVector (a x) (b x)) μ :=
  ((ha.sub hb).smul_const _).sub (ha.smul_const _)

variable (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
include ha hb in
theorem twoScalarPilotVector_memLp :
    MemLp (fun x => twoScalarPilotVector (a x) (b x)) 2 μ := by
  have hs := twoScalarPilotVector_aestronglyMeasurable ha.aestronglyMeasurable hb.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hs).2
  apply ((ha.integrable_sq.const_mul 3).add (hb.integrable_sq.const_mul 2)).mono' (hs.norm.pow 2)
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact twoScalarPilotVector_norm_sq_le _ _

theorem twoScalarPilotVector_mean_zero [IsFiniteMeasure μ]
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hma : (∫ x, a x ∂μ) = 0) (hmb : (∫ x, b x ∂μ) = 0) :
    (∫ x, twoScalarPilotVector (a x) (b x) ∂μ) = 0 := by
  have hai := ha.integrable (by norm_num)
  have hbi := hb.integrable (by norm_num)
  have hs1 : Integrable (fun x => (a x - b x) • pairCoordinateVector 1) μ := (hai.sub hbi).smul_const _
  unfold twoScalarPilotVector
  rw [integral_sub hs1 (hai.smul_const _),
    integral_smul_const, integral_smul_const, integral_sub hai hbi, hma, hmb]
  simp

include ha hb

theorem twoScalarPilotVector_second_le
    {E : ℝ} (hEa : (∫ x, a x ^ 2 ∂μ) ≤ E) (hEb : (∫ x, b x ^ 2 ∂μ) ≤ E) :
    (∫ x, ‖twoScalarPilotVector (a x) (b x)‖ ^ 2 ∂μ) ≤ 5 * E := by
  have h := integral_mono (twoScalarPilotVector_memLp ha hb).norm.integrable_sq
    ((ha.integrable_sq.const_mul 3).add (hb.integrable_sq.const_mul 2))
    (fun x => twoScalarPilotVector_norm_sq_le (a x) (b x))
  change (∫ x, ‖twoScalarPilotVector (a x) (b x)‖ ^ 2 ∂μ) ≤
    (∫ x, 3 * a x ^ 2 + 2 * b x ^ 2 ∂μ) at h
  rw [integral_add (f := fun x => 3 * a x ^ 2) (g := fun x => 2 * b x ^ 2)
    (ha.integrable_sq.const_mul 3) (hb.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at h
  linarith

end

theorem twoScalarPilotVector_measurable {Ω : Type*} [MeasurableSpace Ω]
    {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => twoScalarPilotVector (a x) (b x)) :=
  ((ha.sub hb).smul measurable_const).sub (ha.smul measurable_const)

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]

theorem pairVector_coordinate_memLp
    {M : Measure W} {v : W → PairVector} (hv : MemLp v 2 M) (i : Fin 3) :
    MemLp (fun w => v w i) 2 M := by
  apply hv.mono ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_aestronglyMeasurable hv.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun w => PiLp.norm_apply_le (v w) i

/-- A universal scalar covariance estimate for each of the two fields yields
the actual vector covariance estimate, with its dimension-free factor six. -/
theorem twoScalarPilotVector_test_second_le
    {μ : Measure Ω} {M : Measure W} {a b : Ω → W → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hinta : ∀ v : W → ℝ, MemLp v 2 M → ∀ x, Integrable (fun w => v w * a x w) M)
    (hintb : ∀ v : W → ℝ, MemLp v 2 M → ∀ x, Integrable (fun w => v w * b x w) M)
    (hLa : ∀ v : W → ℝ, MemLp v 2 M →
      MemLp (fun x => ∫ w, v w * a x w ∂M) 2 μ)
    (hLb : ∀ v : W → ℝ, MemLp v 2 M →
      MemLp (fun x => ∫ w, v w * b x w ∂M) 2 μ)
    (hEa : ∀ v : W → ℝ, MemLp v 2 M →
      (∫ x, (∫ w, v w * a x w ∂M) ^ 2 ∂μ) ≤ c * ∫ w, v w ^ 2 ∂M)
    (hEb : ∀ v : W → ℝ, MemLp v 2 M →
      (∫ x, (∫ w, v w * b x w ∂M) ^ 2 ∂μ) ≤ c * ∫ w, v w ^ 2 ∂M)
    {v : W → PairVector} (hv : MemLp v 2 M) :
    (∫ x, PilotFields.test (M := M) (fun x w => twoScalarPilotVector (a x w) (b x w)) v x ^ 2 ∂μ) ≤
      6 * c * ∫ w, ‖v w‖ ^ 2 ∂M := by
  let vA (w : W) := v w 1 - v w 2
  let vB (w : W) := v w 1
  have hvA : MemLp vA 2 M := (pairVector_coordinate_memLp hv 1).sub (pairVector_coordinate_memLp hv 2)
  have hvB := pairVector_coordinate_memLp hv 1
  let A (x : Ω) := ∫ w, vA w * a x w ∂M
  let B (x : Ω) := ∫ w, vB w * b x w ∂M
  have hA := hLa vA hvA
  have hB := hLb vB hvB
  have heq (x : Ω) : PilotFields.test (M := M)
      (fun x w => twoScalarPilotVector (a x w) (b x w)) v x = A x - B x := by
    unfold PilotFields.test
    simp_rw [twoScalarPilotVector_inner]
    exact integral_sub (hinta vA hvA x) (hintb vB hvB x)
  have hsq := integral_mono (hA.sub hB).integrable_sq
    ((hA.integrable_sq.const_mul 2).add (hB.integrable_sq.const_mul 2))
    (fun x => show (A x - B x) ^ 2 ≤ 2 * A x ^ 2 + 2 * B x ^ 2 by
      nlinarith only [sq_nonneg (A x + B x)])
  change (∫ x, (A x - B x) ^ 2 ∂μ) ≤ (∫ x, 2 * A x ^ 2 + 2 * B x ^ 2 ∂μ) at hsq
  rw [integral_add (f := fun x => 2 * A x ^ 2) (g := fun x => 2 * B x ^ 2)
    (hA.integrable_sq.const_mul 2) (hB.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at hsq
  have hweights : (∫ w, vA w ^ 2 + vB w ^ 2 ∂M) ≤ 3 * ∫ w, ‖v w‖ ^ 2 ∂M := by
    have hp (w : W) : vA w ^ 2 + vB w ^ 2 ≤ 3 * ‖v w‖ ^ 2 := by
      have hn : ‖v w‖ ^ 2 = v w 0 ^ 2 + v w 1 ^ 2 + v w 2 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_succ, add_assoc]
      rw [hn]
      dsimp [vA, vB]
      nlinarith only [sq_nonneg (v w 1 + v w 2), sq_nonneg (v w 0), sq_nonneg (v w 2)]
    have hh := integral_mono (hvA.integrable_sq.add hvB.integrable_sq)
      (hv.norm.integrable_sq.const_mul 3) hp
    rwa [integral_const_mul] at hh
  rw [integral_add hvA.integrable_sq hvB.integrable_sq] at hweights
  simp_rw [heq]
  have hca := hEa vA hvA
  have hcb := hEb vB hvB
  nlinarith
end

/-! Construct the primitive common-pair assumptions from genuine scalar
pilot moment estimates; the covariance budget is derived rather than assumed. -/

section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem PairPilotAssumptions.mono_lam {d : ℕ}
    {θ : RegressionParameter d} {k : ℕ} {hk : 0 < k} {μ : Measure Ω}
    {bar : Covariate d × Covariate d → PairVector}
    {η : Ω → Covariate d × Covariate d → PairVector} {Cp W lam lam' : ℝ}
    (hp : PairPilotAssumptions θ k hk μ bar η Cp W lam) (hl : lam ≤ lam') :
    PairPilotAssumptions θ k hk μ bar η Cp W lam' := by
  refine { hp with lamNonnegative := hp.lamNonnegative.trans hl, linearTest := ?_ }
  intro v hv
  exact (hp.linearTest v hv).trans (mul_le_mul_of_nonneg_right hl
    (integral_nonneg (fun w => sq_nonneg ‖v w‖)))

end

end NearlyMinimax
