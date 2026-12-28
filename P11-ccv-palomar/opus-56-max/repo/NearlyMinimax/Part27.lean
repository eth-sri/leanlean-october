module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part05
public import NearlyMinimax.Part06
public import NearlyMinimax.Part07
public import NearlyMinimax.Part25
public import NearlyMinimax.Part26

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
theorem completeSourceSaddle_penalized_numeric_envelope [NeZero d]
    (C : ModelConstants d) (hs : 1 < C.smoothness) (hd : 4*C.smoothness < d)
    (hcf : 0 < cf) (hCB : 0 ≤ CB) (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6)
    (hC7 : 0 ≤ C7) (hch : 0 ≤ ch) (hctr : 0 < ctr) (hcm : 0 < cm)
    (hshift : 1+Real.log (rawCostConstant CB C5 C6 C7 cf ch)+
      (d^2-16*C.smoothness)/(d*(d+4))*highCompleteSourceSaddleTheta C+
      2*d*densityIntervalExponent C.densityLower C.densityUpper/(d+4) < Cω) :
    ∃ c, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let m := highCompleteSourceSaddleCoefficient C
      let theta := highCompleteSourceSaddleTheta C
      let tauM := shrunkDensityExponent C.densityLower C.densityUpper
      let k := lowerSaddleGrid d m theta Cω n
      let eta := cf*k^(-C.smoothness)
      let B := lowerSaddleActivity C.smoothness d m theta Cω tauM n
      ∀ Bl E, 1 ≤ B → 0 ≤ Bl → 0 ≤ E → Bl ≤ CB*B →
      E ≤ lowerSaddleRawEnergyBound C.smoothness d m theta Cω cf C5 C6 C7 ch Bl tauM n →
      (c*paperRiskScale C n)^2 ≤ ctr*eta^4/(1+Bl^2+k^d*E)-
        (effectiveVarianceUpper C-C.varianceLower)^2*highCompleteSourceSaddleTail C Cω cm n := by
  have hab := C.densityLower_lt_one.trans C.one_lt_densityUpper
  let CG := rawCostConstant CB C5 C6 C7 cf ch
  have hCG : 0 < CG := lt_of_lt_of_le zero_lt_one (rawCostConstant_ge_one _ _ _ _ _ _)
  obtain ⟨c,hc,hpen⟩ := eventually_actual_lowerSaddle_penalized_rate_square
    hs hd C.densityLower_pos hab hcf hCG hctr hcm (highHistoryMassMomentConstant_pos d C.densityLower C.densityUpper hab) Cω
  use c,hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hpen,
    tendsto_natCast_atTop_atTop.eventually (eventually_actual_lowerSaddle_raw_cost hs hd C.densityLower_pos hab
    hcf.le hCB hC5 hC6 hC7 hch hshift),eventually_ge_atTop _] with n hn hcst hn2
  dsimp at hn hcst ⊢
  intro Bl E hB hBl hE hBlcap hEcap
  have hden := hcst Bl E hB hBl hBlcap hEcap
  have hcost' : 1+Bl^2+
      lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω n^d*E ≤
      3*CG*lowerSaddleActivity C.smoothness d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω
        (shrunkDensityExponent C.densityLower C.densityUpper) n^2 := by
    rwa [(by simp [lowerSaddleH] : lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
      (highCompleteSourceSaddleTheta C) Cω n^d =
      lowerSaddleH d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω n^(-(d : ℝ)))]
  have hmain := lowerSaddle_cost_risk_reduction (cf := cf)
    _ (by positivity) hCG hctr.le hcost'
  rw [← completeSourceSaddle_eta_eq C Cω cf _] at hmain
  rw [paperRiskScale_eq_rateScale C hn2]
  apply hn.trans
  exact sub_le_sub_right hmain _

theorem minimaxRMS_lower_of_squared_lower (C : ModelConstants d)
     (hr : 0 ≤ r) (h : ENNReal.ofReal (r^2) ≤ minimaxRisk C n) :
    ENNReal.ofReal r ≤ minimaxRMS C n := by
  rw [ENNReal.ofReal_pow hr] at h
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [← ENNReal.rpow_natCast_mul] at hh
  norm_num at hh
  exact hh

def CompleteSaddleCostRiskBudget (C : ModelConstants d)
    (cf CB C5 C6 C7 ch ctr cm Cω : ℝ) (n : ℕ) :=
  let m := highCompleteSourceSaddleCoefficient C
  let theta := highCompleteSourceSaddleTheta C
  let tauM := shrunkDensityExponent C.densityLower C.densityUpper
  let k := lowerSaddleGrid d m theta Cω n
  let eta := cf*k^(-C.smoothness)
  let B := lowerSaddleActivity C.smoothness d m theta Cω tauM n
  ∃ Bl E, 1 ≤ B ∧ 0 ≤ Bl ∧ 0 ≤ E ∧ Bl ≤ CB*B ∧
    E ≤ lowerSaddleRawEnergyBound C.smoothness d m theta Cω cf C5 C6 C7 ch Bl tauM n ∧
    ∀ U,
      ENNReal.ofReal (ctr*eta^4/(1+Bl^2+k^d*E)-
        (effectiveVarianceUpper C-C.varianceLower)^2*highCompleteSourceSaddleTail C Cω cm n) ≤
        minimaxRisk (C.withDomain U) n

section
attribute [local instance] Classical.propDecidable
section
attribute [local irreducible] highUnionSourceDensity highUnionSourceRegression highUnionSourceState
  historyMarkedPrior massPowerNormalizer highRawDensityMass highMarginalRealScore highRealSampleKernel

theorem highCompleteSource_cost_risk_uniform_above [NeZero d]
    (C) (Q : LowSmoothnessTernaryConstants C) (CfrMin) :
    ∃ Cfr eta0 ctr, 1 ≤ Cfr ∧ CfrMin ≤ Cfr ∧ 0 < eta0 ∧ 0 < ctr ∧
      ∀ U, ∀ k D M q : ℕ,
      ∀ (_ : NeZero k) (_ : LinearOrder (HighWindowLabels d k)),
      ∀ hk : 4 ≤ k, ∀ hD : 3 ≤ D, ∀ hq : 1 ≤ q,
      ∀ hM : highCenterResolutionThreshold C ≤ M,
      ∀ lam ell N mu, ∀ hell : 0 < ell, ∀ hellN : ell < N,
      let R := completeSourceRows C k D M q Cfr lam ell N mu
      let Ω := HighCompleteSourceHistory C k D M q Cfr lam ell N mu
      ∀ cf, 0 ≤ cf → highWindowHolderConstant C*cf ≤ C.holderBound →
      let eta := cf*k^(-C.smoothness)
      eta ≤ eta0 →
      ∀ cm, 0 ≤ cm → cm ≤ 1/C.densityUpper →
      ∀ n : ℕ, ∀ E, 0 ≤ E →
      8*highHistoryMassParameter d k C.densityLower C.densityUpper*n ≤ cm/M →
      let Bl := highRowTotalMass R.rowMass/highCenterMix C
      let c := highPathConstant (3^d) Q.ρ eta0
      let Ie := Real.sqrt ((3^d:ℕ)*k^d*E)
      let delta := localScorePathLength c Bl Ie
      ∀ H : ℝ → Ω → HighWindowLabels d k → (r : ℕ) → (Fin r → Covariate d) → ℝ,
      (∀ t ∈ Icc 0 delta, ∀ h j r, Integrable (H t h j r)
        (Measure.pi fun _ => volume.restrict (spatialPatchBox d))) →
      (∀ t ∈ Icc 0 delta, ∀ h j r u, 0 ≤ H t h j r u) →
      (∀ t ∈ Icc 0 delta, ∀ h j r x, (∀ i, x i ∈ highTorusPatch d k j) →
        selectedRawSquareEnergy (highUnionSourceRawNumerator C R r Q.a (Q.v-eta^2*t) eta h j) x ≤
          H t h j r (highPatchProductChart d k j x)) →
      (∀ t ∈ Icc 0 delta, ∀ h,
        highSourceSpatialSeries d k n C.densityLower Q.c (H t h) ≤ (3^d:ℕ)*k^d*E) →
      ENNReal.ofReal (ctr*eta^4/(1+Bl^2+k^d*E)-
        (effectiveVarianceUpper C-C.varianceLower)^2 *
          (2*Real.exp (-(cm/M)^2/(8*highHistoryMassParameter d k C.densityLower C.densityUpper)))) ≤
        minimaxRisk (C.withDomain U) n := by
  obtain ⟨Cfr,eta0,hCfr,hmin,heta0,hpath⟩ := (by
    obtain ⟨Cfm,etam,hCfm,hetam,hmodel⟩ := highUnionSource_original_model_uniform C Q
    obtain ⟨Cfq,etaq,hCfq,hetaq,hfloor⟩ := highUnionSource_ternary_floor_uniform C Q
    let Cfr := max (max Cfm Cfq) CfrMin
    let eta0 := min etam etaq
    have hCfr : 1 ≤ Cfr := (hCfm.trans (by simp)).trans (le_max_left _ _)
    have hCfmfr : Cfm ≤ Cfr := (le_max_left _ _).trans (le_max_left _ _)
    have hCfqfr : Cfq ≤ Cfr := (le_max_right _ _).trans (le_max_left _ _)
    have heta0 : 0 < eta0 := lt_min hetam hetaq
    refine ⟨Cfr,eta0,hCfr,le_max_right _ _,heta0,?_⟩
    intro U k D M q hk0 horder hk hD hq hM lam ell N mu hell hellN
    letI := hk0
    letI := horder
    let R := completeSourceRows C k D M q Cfr lam ell N mu
    let Ω := HighCompleteSourceHistory C k D M q Cfr lam ell N mu
    let E := SourceRowMark d D M q (C.densityLower+1/M) (C.densityUpper-1/M) Cfr lam ell N mu
    have G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu hCfr hell hellN
    have completeSourceRows_mass_positive (i) : 0 < (completeSourceRows C k D M q Cfr lam ell N mu).rowMass i := by
      have ha := high_source_interval_numeric C _ hM
      exact sourceRowMass_positive_actual d k D M q hD hq _ _ ha.1 ha.2 Cfr
        (by linarith) lam ell N mu hell hellN i
    have hpos := completeSourceRows_mass_positive
    letI : StandardBorelSpace (HighUnionMark E) := highUnionMark_standardBorel
    letI := highUnionSourceLaw_probability C R G
    dsimp
    intro cf hcf hcfH
    let eta := cf*k^(-C.smoothness)
    intro heta cm hcm hcmU n T B hT hB hsmall hVbudget heps H hH hH0 hdom hbudget
    let p := highUnionSourceDensity C R
    let F := highUnionSourceRegression C R eta
    have hp : Measurable (Function.uncurry p) := highUnionSourceDensity_joint_measurable C R G
    have hF : Measurable (Function.uncurry F) := highUnionSourceRegression_joint_measurable C R G eta
    let π := highUnionLaw R (highCenterMix C)
    let act := highUnionActivation R (highCenterMix C)
    let Ba := highRowTotalMass R.rowMass/highCenterMix C
    let ν t := historyMarkedPrior (fun i j => j ∈ highNeighborLabels d k i) (3^d) t π act
    have hBa : 0 ≤ Ba := div_nonneg G.total_positive.le (highCenterMix_mem C).1.le
    have hν t ht : IsProbabilityMeasure (ν t) :=
      completeSourcePrior_probability C hD hq hM Cfr lam ell N mu hCfr hell hellN T hT hsmall t ht
    have hV t (ht : t ∈ Icc 0 T) : |Q.v-eta^2*t-Q.v| ≤ Q.ρ := by
      simp [abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg eta)).trans hVbudget
    have hqFloor t ht (h : Ω) x y :
        Q.c ≤ ternaryMass Q.a (F h x) _ y :=
      hfloor k D hk0 horder hk _ inferInstance E inferInstance R _
        (G.mono_frame hCfq hCfqfr) cf hcf
        (heta.trans (min_le_right _ _)) h _ (hV t ht) x y
    have hqPos t ht (h : Ω) x y :
        0 < ternaryMass Q.a _ _ y := Q.c_pos.trans_le (hqFloor t ht h x y)
    have hqNonneg := fun t ht h x y => (hqPos t ht h x y).le
    let θ := highNormalizedParameterPath T hT Q.a Q.v eta Q.a_pos.ne' p F hF hqNonneg
    let bad : ℝ → Set Ω := fun _ => {h | cm/M < |highUnionSourceMass C R h-1|}
    let eps := 2*Real.exp (-(cm/M)^2/(8*highHistoryMassParameter d k C.densityLower C.densityUpper))
    have hm := highUnionSourceMass_measurable C R G
    have hbad t (_ : t ∈ Icc 0 T) : MeasurableSet (bad t) :=
      measurableSet_lt measurable_const (by fun_prop)
    have hlegal (t : ℝ) (ht : t ∈ Icc 0 T) (h : Ω) (hh : h ∉ bad t) :
        Admissible (C.withDomain U) (θ t h) := by
      obtain ⟨_,hlegal⟩ := hmodel U k D hk0 horder hk _ inferInstance E inferInstance inferInstance
        R _ (G.mono_frame hCfm hCfmfr) cf hcf hcfH
        (heta.trans (min_le_left _ _)) cm hcm hcmU h (le_of_not_gt hh) _ (hV t ht)
      grind [highNormalizedParameterPath]
    have hmassEq : (fun h => highRawDensityMass (p h)) = highUnionSourceMass C R := by
      grind [highRawDensityMass, highUnionSourceMass]
    have hmass (t : ℝ) (ht : t ∈ Icc 0 T) :
        Measure.map (fun h => highRawDensityMass (p h)) (ν t) =
        Measure.map (fun h => highRawDensityMass (p h)) (ν 0) := by
      have h1 := completeSourceMass_prior_law C hD hq hM Cfr lam ell N mu hCfr hell hellN T hT hsmall t ht
      have h0 := completeSourceMass_prior_law C hD hq hM Cfr lam ell N mu hCfr hell hellN T hT hsmall 0 ⟨le_rfl,hT⟩
      grind
    have hbadmass t (ht : t ∈ Icc 0 T) :
        (massPowerTilt (ν t) (fun h => highRawDensityMass (p h)) n).real (bad t) ≤ eps := by
      rw [hmassEq]
      exact completeSourceMass_prior_tilted_tail C hD hq hM Cfr lam ell N mu hCfr hell hellN
        (by omega) T hT hsmall n _ heps t ht
    have hfisher (t : ℝ) (ht : t ∈ Icc 0 T) := by
      letI := hν t ht
      exact highUnionSource_raw_fisher_bound C R G hpos (ν t) n hk Q.a (Q.v-eta^2*t) eta Q.c
        Q.a_pos.ne' Q.c_pos (hqFloor t ht)
        (fun j h x => completeSourceDensity_product_zero C hD hq hM Cfr lam ell N mu hCfr hell hellN j h n x)
        (H t) (hH t ht) (hH0 t ht) (hdom t ht) B hB (hbudget t ht)
    have hactm := highUnionActivation_measurable R G.activation_measurable (highCenterMix C)
    have hact := highUnionSourceActivation_centered C R G hpos
    have hab := highUnionSourceActivation_bound C R G hpos
    let P t := highRealSampleKernel n Q.a (Q.v-eta^2*t) p F hp hF ∘ₘ
      massPowerTilt (ν t) (fun h => highRawDensityMass (p h)) n
    let Score t := highMarginalRealScore _
      (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h)
      (ν t) π act n Q.a (Q.v-eta^2*t) eta p F
    letI := historyMarkedReference_probability (fun i j => j ∈ highNeighborLabels d k i)
      (highNeighborLabels_self_mem d k)
      (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) (3^d)
      (one_le_pow₀ (by norm_num : 1 ≤ 3)) (highNeighbor_dependency_card d k) π
    have henergy t (ht : t ∈ Icc 0 T) : ∫ z, Score t z^2 ∂P t ≤ B := by
      letI := hν t ht
      exact (highMarginalRealScore_memLp_energy _ _ _ π act hactm Ba hBa hab n Q.a
        _ eta C.densityLower C.densityUpper Q.a_pos C.densityLower_pos
        p F hp hF (highUnionSourceDensity_coarse_interval C R G) (hqPos t ht)
        (hfisher t ht).1).2.trans (hfisher t ht).2
    have hscore := intervalIntegral_sqrt_energy_le
      (fun t => ∫ z, Score t z^2 ∂P t) T B hT (highHistoryScore_sqrt_energy_intervalIntegrable
      _
      _ _ π act hactm
      Ba hBa hab n Q.a Q.v eta C.densityLower C.densityUpper T B Q.a_pos C.densityLower_pos
      hT p F hp hF hν (highUnionSourceDensity_coarse_interval C R G) hqPos
      (fun t ht => (hfisher t ht).1) fun t ht => (hfisher t ht).2) henergy
    have hsc0 : 0 ≤ ∫ t in 0..T, Real.sqrt (∫ z, Score t z^2 ∂P t) :=
      intervalIntegral.integral_nonneg hT fun _ _ => Real.sqrt_nonneg _
    have hfrac : eta^4*T^2/(2+T*Real.sqrt B)^2 ≤
        eta^4*T^2/(2+∫ t in 0..T, Real.sqrt (∫ z, Score t z^2 ∂P t))^2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact (sq_le_sq₀ (by linarith) (by positivity)).mpr (by linarith)
    have highNormalizedParameterPath_apply (t ht ω) : highNormalizedParameterPath T hT Q.a Q.v eta Q.a_pos.ne' p F hF hqNonneg t ω =
      normalizedDensityTernaryParameter (p ω) _ Q.a _ hF.of_uncurry_left Q.a_pos.ne' (hqNonneg t ht ω) := by
      unfold highNormalizedParameterPath
      grind
    have hout := (ENNReal.ofReal_le_ofReal (sub_le_sub_right hfrac _)).trans (historyMarkedPrior_original_minimax_path_bound
      (fun i j => j ∈ highNeighborLabels d k i) (highNeighborLabels_self_mem d k)
      _ (3^d)
      (one_le_pow₀ (by norm_num)) (highNeighbor_dependency_card d k)
      π act hactm hact Ba T hBa hT hab hsmall (C.withDomain U) n Q.a Q.v eta
      C.densityLower C.densityUpper B eps Q.a_pos C.densityLower_pos p F hp hF
      (highUnionSourceDensity_coarse_interval C R G) hqPos hmass θ
      (highNormalizedParameterPath_apply)
      (fun t ht => Q.effective_interval (hV t ht)) bad hbad hlegal hbadmass
      (fun t ht => (hfisher t ht).1) fun t ht => (hfisher t ht).2)
    grind [ModelConstants.withDomain, effectiveVarianceUpper] : ∃ Cfr eta0, 1 ≤ Cfr ∧ CfrMin ≤ Cfr ∧ 0 < eta0 ∧
    ∀ U, ∀ k D M q : ℕ,
    ∀ (_ : NeZero k) (_ : LinearOrder (HighWindowLabels d k)),
    ∀ hk : 4 ≤ k, ∀ hD : 3 ≤ D, ∀ hq : 1 ≤ q,
    ∀ hM : highCenterResolutionThreshold C ≤ M,
    ∀ lam ell N mu, ∀ hell : 0 < ell, ∀ hellN : ell < N,
    let R := completeSourceRows C k D M q Cfr lam ell N mu
    let Ω := HighCompleteSourceHistory C k D M q Cfr lam ell N mu
    ∀ cf, 0 ≤ cf → highWindowHolderConstant C*cf ≤ C.holderBound →
    let eta := cf*k^(-C.smoothness)
    eta ≤ eta0 →
    ∀ cm, 0 ≤ cm → cm ≤ 1/C.densityUpper →
    ∀ n : ℕ, ∀ T B, ∀ hT : 0 ≤ T, 0 ≤ B →
    T*(highRowTotalMass R.rowMass/highCenterMix C)/historyReferenceRho (3^d) ≤
      1/(2+8*(3^d:ℕ)^2) →
    eta^2*T ≤ Q.ρ →
    8*highHistoryMassParameter d k C.densityLower C.densityUpper*n ≤ cm/M →
    ∀ H : ℝ → Ω → HighWindowLabels d k → (r : ℕ) → (Fin r → Covariate d) → ℝ,
    (∀ t ∈ Icc 0 T, ∀ h j r, Integrable (H t h j r)
      (Measure.pi fun _ => volume.restrict (spatialPatchBox d))) →
    (∀ t ∈ Icc 0 T, ∀ h j r u, 0 ≤ H t h j r u) →
    (∀ t ∈ Icc 0 T, ∀ h j r x, (∀ i, x i ∈ highTorusPatch d k j) →
      selectedRawSquareEnergy (highUnionSourceRawNumerator C R r Q.a (Q.v-eta^2*t) eta h j) x ≤
        H t h j r (highPatchProductChart d k j x)) →
    (∀ t ∈ Icc 0 T, ∀ h, highSourceSpatialSeries d k n C.densityLower Q.c (H t h) ≤ B) →
    ENNReal.ofReal (eta^4*T^2/(2+T*Real.sqrt B)^2-
      (effectiveVarianceUpper C-C.varianceLower)^2 *
        (2*Real.exp (-(cm/M)^2/(8*highHistoryMassParameter d k C.densityLower C.densityUpper)))) ≤
      minimaxRisk (C.withDomain U) n)
  let c := highPathConstant (3^d) Q.ρ eta0
  have hc : 0 < c := highPathConstant_pos _ Q.ρ_pos heta0
  refine ⟨Cfr,eta0,c^2/(3*(3^d:ℕ)*(2+c)^2),hCfr,hmin,heta0,by positivity,?_⟩
  intro U k D M q hk0 horder hk hD hq hM lam ell N mu hell hellN
  dsimp
  intro cf hcf hcfH heta cm hcm hcmU n E hE heps H hH hH0 hdom hbudget
  let eta := cf*k^(-C.smoothness)
  let Bl := highRowTotalMass (completeSourceRows C k D M q Cfr lam ell N mu).rowMass/highCenterMix C
  let Ie := Real.sqrt ((3^d:ℕ)*k^d*E)
  let delta := localScorePathLength c Bl Ie
  have hBl : 0 ≤ Bl := div_nonneg (completeSourceRows_guards C k D M q hD hq hM Cfr lam ell N mu hCfr hell hellN).total_positive.le (highCenterMix_mem C).1.le
  have hI : 0 ≤ Ie := Real.sqrt_nonneg _
  have hdelt : 0 < delta := div_pos hc (by positivity)
  have hnumE : 0 ≤ k^d*E := by positivity
  have hbudget0 : 0 ≤ (3^d:ℕ)*k^d*E := by positivity
  have highPath_update_budget (Δ) : localScorePathLength (highPathConstant Δ Q.ρ eta0) Bl Ie * Bl / historyReferenceRho Δ ≤
    1 / (2 + 8 * Δ ^ 2) := by
    have hb : localScorePathLength (highPathConstant Δ Q.ρ eta0) Bl Ie * Bl ≤
        highPathConstant Δ Q.ρ eta0 := by
      have h := localScorePathLength_energy_le (highPathConstant_pos Δ Q.ρ_pos heta0).le hI hBl
      grind [localScorePathLength]
    have hcb : highPathConstant Δ Q.ρ eta0 ≤
        historyReferenceRho Δ / (2 + 8 * Δ ^ 2) :=
      (min_le_right _ _).trans (by simp)
    apply (div_le_iff₀ (historyReferenceRho_pos Δ)).mpr
    grind
  have hsmall := highPath_update_budget (3^d)
  have hV := highPath_variance_budget (3^d) Q.ρ_pos heta0 hBl hI (by positivity) heta
  have hIE : Ie^2 = (3^d:ℕ)*((k:ℝ)^d*E) := by
    grind
  have hK : (1:ℝ) ≤ (3^d:ℕ) := by exact_mod_cast one_le_pow₀ (by simp)
  have hout := (ENNReal.ofReal_le_ofReal (sub_le_sub_right (score_cost_scaled_numeric (eta := eta) hc hBl hI (mul_nonneg hdelt.le hI)
    (by rfl) hK hnumE hIE) _)).trans (hpath U k D M q hk0 horder hk hD hq hM lam ell N mu hell hellN
    cf hcf hcfH heta cm hcm hcmU n delta _ hdelt.le hbudget0
    hsmall hV heps H hH hH0 hdom hbudget)
  gcongr
end

section
attribute [local irreducible] sourceRowData highRowTotalMass
  highUnionSourceDensity highUnionSourceState historyMarkedAppend
/-- The exact parameter has the paper's inverse-grid-cardinality dependence. -/
theorem highHistoryMassParameter_eq (d k a b) (hk : 0 < k) :
    highHistoryMassParameter d k a b = 2^(2*d) * (b-a)^2 / (8 * k^d) := by
  unfold highHistoryMassParameter
  rw [div_pow, Nat.mul_comm 2 d, pow_mul]
  field_simp

theorem highHistoryMassParameter_eq_hpower (d k a b) (hk : 0 < k) :
    highHistoryMassParameter d k a b = highHistoryMassMomentConstant d a b * (k : ℝ)⁻¹^d := by
  rw [highHistoryMassParameter_eq d k a b hk]
  unfold highHistoryMassMomentConstant
  ring

theorem highHistoryMassParameter_lowerSaddle (d m θ C a b x) :
    highHistoryMassParameter d (lowerSaddleGrid d m θ C x) a b =
      highHistoryMassMomentConstant d a b * lowerSaddleH d m θ C x^(d : ℝ) := by
  rw [highHistoryMassParameter_eq_hpower d _ a b
    (by exact_mod_cast lowerSaddleGrid_positive _ m θ C x)]
  simp [lowerSaddleH]

theorem paper_lower_sharp (C : ModelConstants d) : LowerSharpClaim C := by
  classical
  intro hreg
  letI := NeZero.of_pos C.dimension_pos
  obtain ⟨Q⟩ := lowSmoothnessTernaryConstants_exists C
  obtain ⟨Cfr0,etaG,hCfr0,hetaG,hgeometry⟩ := completeSaddleGeometry_witness C Q hreg.1 hreg.2
  obtain ⟨Cfr,eta0,ctr,hCfr,hmin,heta0,hctr,hcost⟩ :=
    highCompleteSource_cost_risk_uniform_above C Q Cfr0
  obtain ⟨cf,cm,hcf,hHolder,hcm,hcmU⟩ := completeSourceSaddle_numeric_constants C
  let q := lowerSaddleResponseOrder C.smoothness d
  let lam := spatialInterpolationLambda d
  have completeSaddle_lower_rate_of_actual_cost_budget (hcost : ∀ Cω, ∀ᶠ n : ℕ in atTop,
      CompleteSaddleCostRiskBudget C cf (completeSourceSaddleActivityConstant C q Cfr lam) (completeSaddleDefectConstant C Q Cfr) (completeSaddleAliasConstant C Q Cfr) (completeSaddleFieldConstant C Q Cfr) (completeSaddleExteriorConstant C Q) ctr cm Cω n) : ∃ c, 0 < c ∧ ∃ n₀, 2 ≤ n₀ ∧
    ∀ (U) (n), n₀ ≤ n →
      ENNReal.ofReal (c*paperRiskScale C n) ≤ minimaxRMS (C.withDomain U) n := by
    let Cω := 1+Real.log (rawCostConstant (completeSourceSaddleActivityConstant C q Cfr lam) (completeSaddleDefectConstant C Q Cfr) (completeSaddleAliasConstant C Q Cfr) (completeSaddleFieldConstant C Q Cfr) cf (completeSaddleExteriorConstant C Q))+
      (d^2-16*C.smoothness)/(d*(d+4))*highCompleteSourceSaddleTheta C+
      2*d*densityIntervalExponent C.densityLower C.densityUpper/(d+4)+1
    obtain ⟨c,hc,hrate⟩ := completeSourceSaddle_penalized_numeric_envelope C hreg.1 hreg.2
      hcf ((completeSourceSaddleActivityConstant_pos C q Cfr lam).le) ((completeSaddleDefectConstant_pos C Q Cfr).le) ((completeSaddleAliasConstant_pos C Q Cfr).le) ((completeSaddleFieldConstant_pos C Q Cfr).le) ((completeSaddleExteriorConstant_pos C Q).le) hctr hcm (Cω := Cω) (by linarith)
    have hall : ∀ᶠ n : ℕ in atTop,
        2 ≤ n ∧ ∀ U : ExtensionDomain d,
          ENNReal.ofReal (c*paperRiskScale C n) ≤ minimaxRMS (C.withDomain U) n := by
      filter_upwards [hcost Cω,hrate,eventually_ge_atTop _] with n hcostn hraten hn
      rcases hcostn with ⟨Bl,E,hB,hBl,hE,hBlcap,hEcap,hrisk⟩
      refine ⟨hn,fun U => ?_⟩
      apply minimaxRMS_lower_of_squared_lower _
        (mul_pos hc (paperRiskScale_pos C hn)).le
      exact (ENNReal.ofReal_le_ofReal (by grind)).trans (hrisk U)
    obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 hall
    exact ⟨c,hc,n₀,by grind,by grind⟩
  apply completeSaddle_lower_rate_of_actual_cost_budget
  intro Cω
  filter_upwards [hgeometry Cfr cf hmin hcf Cω,
    tendsto_natCast_atTop_atTop.eventually
      (eventually_completeSourceSaddle_parameters C hreg.1 hreg.2 hcf heta0 hcm Cω),
    tendsto_natCast_atTop_atTop.eventually
      (completeSourceSaddleActivity_eventually_bound C hreg.1 hreg.2 q Cfr lam Cω)] with n hgeo hp hactivity
  let m := highCompleteSourceSaddleCoefficient C
  let theta := highCompleteSourceSaddleTheta C
  let k := lowerSaddleGrid d m theta Cω n
  let M := completeSaddleM C n
  let D := completeSaddleD C n
  let N := completeSaddleN C Cω n
  let ell := completeSaddleEll C Cω n
  let mu := completeSaddleMu C Cω n
  let eta := cf*k^(-C.smoothness)
  obtain ⟨hk,hD,hM,hell,hellN,heta,heps,hB⟩ := hp
  have hk' : 4 ≤ k := hk
  have hD' := hD
  have hM' := hM
  letI : NeZero k := ⟨by omega⟩
  letI :=
    LinearOrder.lift' _
      (Fintype.equivFin (HighWindowLabels d k)).injective
  obtain ⟨E,hE,hEcap,hHI,hH0,hdom,hseries⟩ := hgeo inferInstance inferInstance
  have hq : 1 ≤ q := by grind [lowerSaddleResponseOrder]
  let Bl := highRowTotalMass (completeSourceRows C k D M q Cfr lam ell N mu).rowMass/highCenterMix C
  have hBl := div_nonneg (completeSourceRows_guards C k D M q hD' hq hM' Cfr lam ell N mu hCfr hell hellN).total_positive.le (highCenterMix_mem C).1.le
  use Bl,E,hB,hBl,hE,hactivity,hEcap
  intro U
  let Ie := Real.sqrt ((3^d : ℕ)*k^d*E)
  have heta0' : 0 ≤ eta := by positivity
  have hV t (ht : t ∈ Icc 0 (localScorePathLength (highPathConstant (3^d) Q.ρ eta0) Bl Ie)) : |Q.v-eta^2*t-Q.v| ≤ Q.ρ := by
    simp [abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg eta)).trans (highPath_variance_budget _ Q.ρ_pos heta0 hBl
    (Real.sqrt_nonneg _) heta0' heta)
  have hetaEq := completeSourceSaddle_eta_eq C Cω cf n
  have highHistoryMass_saddle_tail_eq (x) : 2 * Real.exp (-(cm / lowerSaddleM m x)^2 /
    (8 * highHistoryMassParameter d (lowerSaddleGrid d m theta Cω x) C.densityLower C.densityUpper)) =
    lowerSaddleExceptionalTail d m theta Cω (cm^2 / (8 * highHistoryMassMomentConstant d C.densityLower C.densityUpper)) x := by grind [highHistoryMassParameter_lowerSaddle, lowerSaddleExceptionalTail]
  have htail : 2*Real.exp (-(cm/M)^2/
      (8*highHistoryMassParameter d k C.densityLower C.densityUpper)) =
      highCompleteSourceSaddleTail C Cω cm n :=
    highHistoryMass_saddle_tail_eq n
  simpa [htail] using hcost U k D M q inferInstance inferInstance hk' hD' hq hM' lam ell N mu hell hellN
    cf hcf.le hHolder heta cm hcm.le hcmU n E hE heps
    _
    (fun _t _ht _h _j r => hHI r)
    (fun _t _ht _h _j r u => hH0 r u)
    fun t ht h j r x hx => by
      simpa [← hetaEq] using hdom _ (hV t ht) h j r x hx
    fun _t _ht _h => hseries
end

end

section
open Matrix MvPolynomial
abbrev AnchoredCoefficientSpace (d ℓ) := EuclideanSpace ℝ (AnchoredIndex d ℓ)

def anchoredQuadratic (u) (c : AnchoredCoefficientSpace d ℓ) :=
  c.ofLp ⬝ᵥ anchoredGram u *ᵥ c.ofLp

theorem anchoredGram_entry_continuous (γ δ : AnchoredIndex d ℓ) :
    Continuous fun u => anchoredGram u γ δ := continuous_parametric_integral_of_continuous
    ((anchoredFeature_continuous γ).mul (anchoredFeature_continuous δ))
    (unitCube_isCompact d)

theorem anchoredQuadratic_continuous :
    Continuous fun z : Covariate d × AnchoredCoefficientSpace d ℓ =>
      anchoredQuadratic z.1 z.2 := by
  apply continuous_finset_sum
  intro γ hγ
  apply Continuous.mul (by fun_prop)
  apply continuous_finset_sum
  intro δ hδ
  exact ((anchoredGram_entry_continuous γ δ).comp continuous_fst).mul
    (by fun_prop)

theorem anchoredQuadratic_smul (u a) (c : AnchoredCoefficientSpace d ℓ) :
    anchoredQuadratic u (a • c) = a ^ 2 * anchoredQuadratic u c := by
  change ∑ γ, a * c γ * ∑ δ, anchoredGram u γ δ * (a * c δ) =
    a ^ 2 * ∑ γ, c γ * ∑ δ, anchoredGram u γ δ * c δ
  simp_rw [Finset.mul_sum]
  ring

/-- Compactness supplies uniform positive lower and finite upper bounds on
all anchor Grams. These constants are proved to exist from concrete monomials. -/
theorem anchoredGram_uniform_bounds [Nonempty (AnchoredIndex d ℓ)] :
    ∃ cB CB, 0 < cB ∧ 0 < CB ∧
      ∀ u ∈ unitCube d, ∀ c : AnchoredCoefficientSpace d ℓ,
        cB * ‖c‖ ^ 2 ≤ anchoredQuadratic u c ∧
        anchoredQuadratic u c ≤ CB * ‖c‖ ^ 2 := by
  classical
  let S : Set (Covariate d × AnchoredCoefficientSpace d ℓ) :=
    unitCube d ×ˢ Metric.sphere 0 1
  have hS : IsCompact S := (unitCube_isCompact d).prod (isCompact_sphere 0 1)
  have hSne : S.Nonempty := by
    refine ⟨(0, EuclideanSpace.single (Classical.choice inferInstance) 1), ?_, ?_⟩
    · intro i; simp
    simp
  obtain ⟨zmin, hzmin, hmin⟩ := hS.exists_isMinOn hSne anchoredQuadratic_continuous.continuousOn
  obtain ⟨zmax, hzmax, hmax⟩ := hS.exists_isMaxOn hSne anchoredQuadratic_continuous.continuousOn
  have hzminne : zmin.2 ≠ 0 := by
    intro he
    have hh := hzmin.2
    simp_all
  use anchoredQuadratic zmin.1 zmin.2, max 1 (anchoredQuadratic zmax.1 zmax.2),
    (by
      have hcf : zmin.2.ofLp ≠ 0 := by
        simp_all
      have h := (anchoredGram_posDef zmin.1).dotProduct_mulVec_pos hcf
      positivity), by simp
  intro u hu c
  by_cases hc : c = 0
  · subst c
    simp [anchoredQuadratic]
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let c' := ‖c‖⁻¹ • c
  have hnorm : ‖c'‖ = 1 := by
    simp [c', norm_smul, hn.ne']
  have huc : (u, c') ∈ S := ⟨hu, by simp_all⟩
  have hlo : anchoredQuadratic zmin.1 zmin.2 ≤ anchoredQuadratic u c' := hmin huc
  have hup := (hmax huc).trans (le_max_right 1 _)
  have hscale : anchoredQuadratic u c = ‖c‖ ^ 2 * anchoredQuadratic u c' := by
    grind [anchoredQuadratic_smul]
  constructor
  all_goals nlinarith

/-- The concrete index set is nonempty in the manuscript's sharp regime. -/
theorem anchoredIndex_nonempty (hd : 0 < d) (hℓ : 0 < ℓ) :
    Nonempty (AnchoredIndex d ℓ) := by
  classical
  let γ : PolynomialBox d ℓ := fun i => if i = ⟨0, hd⟩ then ⟨1, by omega⟩ else 0
  have hs : ∑ i, (γ i).val = 1 := by
    simp only [γ, apply_ite]
    simp
  exact ⟨⟨γ, by grind⟩⟩

/-- Density-weighted actual population Gram on the normalized cube. -/
def anchoredDensityGram (u : Covariate d) (p : Covariate d → ℝ) :
    Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ :=
  fun γ δ => ∫ w, p w * (anchoredFeature u w γ * anchoredFeature u w δ) ∂cubeVolume d

theorem anchoredDensityGram_isHermitian (u)
    (p : Covariate d → ℝ) : (anchoredDensityGram (ℓ := ℓ) u p).IsHermitian := by
  ext γ δ
  simp [anchoredDensityGram]
  grind

theorem anchoredDensityGram_product_integrable (u p) (hpmeas : Measurable p) (b)
    (hp : ∀ᵐ w ∂cubeVolume d, 0 ≤ p w ∧ p w ≤ b) (γ δ : AnchoredIndex d ℓ) :
    Integrable (fun w => p w * (anchoredFeature u w γ * anchoredFeature u w δ))
      (cubeVolume d) := by
  apply (anchoredFeature_product_integrable u γ δ).bdd_mul hpmeas.aestronglyMeasurable
  exact hp.mono fun w hw => by rw [Real.norm_eq_abs, abs_of_nonneg hw.1]; linarith

/-- Density bounds yield the exact quadratic-form comparison in Lemma U1(3). -/
theorem anchoredDensityGram_quadratic_bounds (u p) (hpmeas : Measurable p) (a b) (ha : 0 ≤ a)
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b) (c : AnchoredIndex d ℓ → ℝ) :
    a * c ⬝ᵥ anchoredGram u *ᵥ c ≤ c ⬝ᵥ anchoredDensityGram u p *ᵥ c ∧
      c ⬝ᵥ anchoredDensityGram u p *ᵥ c ≤ b * c ⬝ᵥ anchoredGram u *ᵥ c := by
  have hp0 : ∀ᵐ w ∂cubeVolume d, 0 ≤ p w ∧ p w ≤ b :=
    hp.mono (by grind)
  let f := fun w => (∑ γ, c γ * anchoredFeature u w γ) ^ 2
  have hf : Continuous f := by
    apply Continuous.pow
    apply continuous_finset_sum
    intro γ hγ
    exact ((anchoredMonomial_continuous γ).comp
      (continuous_id.sub continuous_const)).const_mul _
  have hi : Integrable f (cubeVolume d) :=
    ContinuousOn.integrableOn_compact (unitCube_isCompact d) hf.continuousOn
  have hpi := by
    apply hi.bdd_mul hpmeas.aestronglyMeasurable
    exact hp0.mono fun w hw => by rw [Real.norm_eq_abs, abs_of_nonneg hw.1]; linarith
  rw [anchoredGram_quadratic, (by
    classical
    have heq : (fun w => p w * (∑ γ, c γ * anchoredFeature u w γ) ^ 2) =
        fun w => ∑ γ, ∑ δ, c γ *
          (p w * (anchoredFeature u w γ * anchoredFeature u w δ)) * c δ := by
      funext w
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      congr! with γ hγ
      rw [Finset.mul_sum, Finset.mul_sum]
      grind
    rw [heq, integral_finset_sum]
    · change ∑ γ, c γ * ∑ δ, anchoredDensityGram u p γ δ * c δ = _
      simp [Finset.mul_sum, anchoredDensityGram]
      congr! with γ hγ
      rw [integral_finset_sum]
      · simp_rw [integral_mul_const, integral_const_mul]
        ring
      · intro δ hδ
        exact ((anchoredDensityGram_product_integrable u p hpmeas b hp0 γ δ).const_mul
          _).mul_const _
    · intro γ hγ
      exact integrable_finset_sum _ fun δ hδ =>
        ((anchoredDensityGram_product_integrable u p hpmeas b hp0 γ δ).const_mul
          _).mul_const _ : c ⬝ᵥ anchoredDensityGram u p *ᵥ c =
    ∫ w, p w * (∑ γ, c γ * anchoredFeature u w γ) ^ 2 ∂cubeVolume d),
    ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono_ae (hi.const_mul a) hpi (hp.mono fun w hw =>
      mul_le_mul_of_nonneg_right hw.1 (sq_nonneg _)), integral_mono_ae hpi (hi.const_mul b) (hp.mono fun w hw =>
      mul_le_mul_of_nonneg_right hw.2 (sq_nonneg _))⟩

end

section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
/-- The inverse positive square root of the known Lebesgue Gram. -/
def anchoredWhitening (u : Covariate d) :
    Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ :=
  (CFC.sqrt (anchoredGram u))⁻¹

theorem anchoredGram_sqrt_isUnit (u : Covariate d) :
    IsUnit (CFC.sqrt (anchoredGram (ℓ := ℓ) u)) :=
  (CFC.isUnit_sqrt_iff _ (anchoredGram_posDef u).posSemidef.nonneg).mpr
    (anchoredGram_posDef u).isUnit

theorem anchoredWhitening_isHermitian (u : Covariate d) :
    (anchoredWhitening (ℓ := ℓ) u).IsHermitian :=
  (Matrix.LE.le.posSemidef (by simp)).isHermitian.inv

/-- The symmetric whitened population matrix used in the inverse approximation. -/
def anchoredWhitenedGram (u : Covariate d) (p : Covariate d → ℝ) :
    Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ :=
  anchoredWhitening u * anchoredDensityGram u p * anchoredWhitening u

theorem anchoredWhitenedGram_isHermitian (u)
    (p : Covariate d → ℝ) : (anchoredWhitenedGram (ℓ := ℓ) u p).IsHermitian := by
  have h := Matrix.isHermitian_conjTranspose_mul_mul (anchoredWhitening (ℓ := ℓ) u)
    (anchoredDensityGram_isHermitian u p)
  rwa [(anchoredWhitening_isHermitian u).eq] at h

theorem anchoredWhitening_gram_identity (u : Covariate d) :
    anchoredWhitening (ℓ := ℓ) u * anchoredGram u * anchoredWhitening u = 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (anchoredGram_sqrt_isUnit (ℓ := ℓ) u)
  exact (congrArg (fun M => anchoredWhitening u * M * anchoredWhitening u)
        (CFC.sqrt_mul_sqrt_self _ (anchoredGram_posDef u).posSemidef.nonneg).symm).trans (by
      unfold anchoredWhitening
      simp_all)

/-- The actual normalized population Gram has spectrum in the density interval. -/
theorem anchoredWhitenedGram_spectrum (u p) (hpmeas : Measurable p) (a b) (ha : 0 ≤ a)
    (hp : ∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b) :
    spectrum ℝ (anchoredWhitenedGram (ℓ := ℓ) u p) ⊆ Set.Icc a b := by
  have hs : a • (1 : Matrix _ (AnchoredIndex d ℓ) ℝ) ≤ anchoredWhitenedGram u p ∧
    anchoredWhitenedGram u p ≤ b • (1 : Matrix _ (AnchoredIndex d ℓ) ℝ) := by
    have h : (anchoredDensityGram (ℓ := ℓ) u p - a • anchoredGram u).PosSemidef ∧
      (b • anchoredGram u - anchoredDensityGram (ℓ := ℓ) u p).PosSemidef := by
      constructor
      · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          ((anchoredDensityGram_isHermitian u p).sub
            ((anchoredGram_isHermitian u).smul (by rfl)))
        intro c
        simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul]
        exact sub_nonneg.mpr (anchoredDensityGram_quadratic_bounds u p hpmeas a b ha hp c).1
      · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (((anchoredGram_isHermitian u).smul (by rfl)).sub
            (anchoredDensityGram_isHermitian u p))
        intro c
        simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul]
        exact sub_nonneg.mpr (anchoredDensityGram_quadratic_bounds u p hpmeas a b ha hp c).2
    constructor
    have anchoredWhitening_gram_identity : anchoredWhitening (ℓ := ℓ) u * anchoredGram u * anchoredWhitening u = 1 := by
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (anchoredGram_sqrt_isUnit (ℓ := ℓ) u)
      exact (congrArg (fun M => anchoredWhitening u * M * anchoredWhitening u)
            (CFC.sqrt_mul_sqrt_self _ (anchoredGram_posDef u).posSemidef.nonneg).symm).trans (by
          unfold anchoredWhitening
          simp_all)
    · have hlo := h.1.conjTranspose_mul_mul_same (anchoredWhitening u)
      rw [(anchoredWhitening_isHermitian u).eq] at hlo
      simp [Matrix.mul_sub, Matrix.sub_mul, anchoredWhitening_gram_identity] at hlo
      exact hlo
    · have hup := h.2.conjTranspose_mul_mul_same (anchoredWhitening u)
      rw [(anchoredWhitening_isHermitian u).eq] at hup
      simp [Matrix.mul_sub, Matrix.sub_mul, anchoredWhitening_gram_identity] at hup
      exact hup
  intro t ht
  exact ⟨(algebraMap_le_iff_le_spectrum (anchoredWhitenedGram_isHermitian u p)).mp (by simpa [Algebra.algebraMap_eq_smul_one] using hs.1) t ht,
    (le_algebraMap_iff_spectrum_le (anchoredWhitenedGram_isHermitian u p)).mp (by
    simpa [Algebra.algebraMap_eq_smul_one] using hs.2) t ht⟩

/-- A genuine matrix unit implementing the population similarity transform. -/
def anchoredSimilarityUnit (u : Covariate d) :
    (Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ)ˣ :=
  (anchoredGram_sqrt_isUnit u).unit⁻¹

@[simp] theorem anchoredSimilarityUnit_val (u : Covariate d) :
    (anchoredSimilarityUnit (ℓ := ℓ) u).val = anchoredWhitening u := by
  rw [anchoredSimilarityUnit, Matrix.coe_units_inv]
  rfl

@[simp] theorem anchoredSimilarityUnit_inv_val (u : Covariate d) :
    (anchoredSimilarityUnit (ℓ := ℓ) u)⁻¹.val = CFC.sqrt (anchoredGram u) := by
  rfl

theorem anchoredWhitening_square (u : Covariate d) :
    (anchoredGram (ℓ := ℓ) u)⁻¹ = anchoredWhitening u * anchoredWhitening u := (congrArg Inv.inv (CFC.sqrt_mul_sqrt_self _
        (anchoredGram_posDef u).posSemidef.nonneg).symm).trans (Matrix.mul_inv_rev _ _)

/-- The actual preconditioned Gram is similar to the Hermitian spectral matrix. -/
theorem anchored_preconditioned_similarity (u)
    (p : Covariate d → ℝ) :
    (anchoredSimilarityUnit (ℓ := ℓ) u)⁻¹.val *
      ((anchoredGram u)⁻¹ * anchoredDensityGram u p) *
      (anchoredSimilarityUnit (ℓ := ℓ) u).val = anchoredWhitenedGram u p := by
  rw [anchoredSimilarityUnit_val, anchoredSimilarityUnit_inv_val, anchoredWhitening_square (ℓ := ℓ) u]
  simp [← Matrix.mul_assoc, anchoredWhitenedGram]
  rw [show CFC.sqrt _ * anchoredWhitening u = 1 by
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (anchoredGram_sqrt_isUnit (ℓ := ℓ) u)), one_mul]

theorem anchoredGram_continuous :
    Continuous (anchoredGram (d := d) (ℓ := ℓ)) :=
  continuous_matrix anchoredGram_entry_continuous

theorem anchoredGram_sqrt_continuous :
    Continuous fun u : Covariate d => CFC.sqrt (anchoredGram (ℓ := ℓ) u) := CFC.continuousOn_sqrt.comp_continuous anchoredGram_continuous
    fun u => (anchoredGram_posDef u).posSemidef.nonneg

theorem anchoredWhitening_continuous :
    Continuous (anchoredWhitening (d := d) (ℓ := ℓ)) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (anchoredGram_sqrt_isUnit (ℓ := ℓ) u)
  have hinv : ContinuousAt Ring.inverse (CFC.sqrt (anchoredGram (ℓ := ℓ) u)).det := by
    measurability
  exact (continuousAt_matrix_inv _ hinv).comp
    (x := u) ((anchoredGram_sqrt_continuous).continuousAt)

end

section
open Matrix
open scoped Matrix.Norms.L2Operator
/-- The normalized scalar-feature moment before known-Gram preconditioning. -/
def anchoredVectorMoment (u : Covariate d)
    (p g : Covariate d → ℝ) : AnchoredIndex d ℓ → ℝ :=
  fun γ => ∫ w, p w * anchoredFeature u w γ * g w ∂cubeVolume d

/-- The actual density and regression vector moments in the manuscript. -/
def anchoredPreconditionedMoment (u : Covariate d)
    (p g : Covariate d → ℝ) : AnchoredIndex d ℓ → ℝ :=
  (anchoredGram u)⁻¹ *ᵥ anchoredVectorMoment u p g

theorem anchoredVectorMoment_norm_bound (u)
    (hu : u ∈ unitCube d) (p g b F)
    (hb : 0 ≤ b) (hF : 0 ≤ F)
    (hp : ∀ᵐ w ∂cubeVolume d, 0 ≤ p w ∧ p w ≤ b)
    (hg : ∀ w ∈ unitCube d, |g w| ≤ F) :
    ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm (anchoredVectorMoment u p g)‖ ≤
      Real.sqrt (Fintype.card (AnchoredIndex d ℓ)) * (b * F) := by
  let v := (EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm (anchoredVectorMoment u p g)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  constructor
  · positivity
  · calc
      _ ≤ ∑ _γ : AnchoredIndex d ℓ, (b * F) ^ 2 := by
        apply Finset.sum_le_sum
        intro γ hγ
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        let := cubeVolume_isProbability d
        have hbound : ∀ᵐ w ∂cubeVolume d,
            ‖p w * anchoredFeature u w γ * g w‖ ≤ b * F := by
          filter_upwards [hp, ae_restrict_mem (show MeasurableSet (unitCube d) from
            (unitCube_isCompact d).isClosed.measurableSet)] with w hw hcube
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw.1]
          have hφ : |anchoredFeature u w γ| ≤ 1 := by
            apply anchoredMonomial_abs_le_one
            intro i
            change |w i - u i| ≤ 1
            rw [abs_le]
            constructor <;> linarith [(hu i).1, (hu i).2, (hcube i).1, (hcube i).2]
          have hφ0 := abs_nonneg anchoredFeature u w γ
          have hg0 := abs_nonneg g w
          calc
            p w * |anchoredFeature u w γ| * |g w| ≤ b * 1 * F :=
              mul_le_mul (by nlinarith) (by grind) hg0 (by positivity)
            _ = _ := by ring
        simpa [anchoredVectorMoment]
          using norm_integral_le_of_norm_le_const hbound
      _ = Fintype.card (AnchoredIndex d ℓ) * (b * F) ^ 2 := by simp
      _ = _ := by
        grind

/-- The actual known-Gram inverse has a fixed finite bound on all cube anchors. -/
theorem anchoredGram_inverse_uniform_bound :
    ∃ N, 0 < N ∧ ∀ u ∈ unitCube d, ‖(anchoredGram (ℓ := ℓ) u)⁻¹‖ ≤ N := by
  have hc : Continuous fun u : Covariate d => (anchoredGram (ℓ := ℓ) u)⁻¹ := by
    exact funext anchoredWhitening_square ▸ anchoredWhitening_continuous (ℓ := ℓ).mul anchoredWhitening_continuous
  obtain ⟨M, hM⟩ := (unitCube_isCompact d).bddAbove_image hc.norm.continuousOn
  use max 1 M, by simp
  intro u hu
  exact (hM (by tauto)).trans (by simp)

/-- A uniform scalar bound for every actual preconditioned vector family. -/
theorem anchoredPreconditionedMoment_uniform_bound
    (b F) (hb : 0 ≤ b) (hF : 0 ≤ F) :
    ∃ W, 0 < W ∧ ∀ u ∈ unitCube d, ∀ p g,
      (∀ᵐ w ∂cubeVolume d, 0 ≤ p w ∧ p w ≤ b) →
      (∀ w ∈ unitCube d, |g w| ≤ F) →
      ‖anchoredPreconditionedMoment (ℓ := ℓ) u p g‖ ≤ W := by
  obtain ⟨N, hN, hNu⟩ := anchoredGram_inverse_uniform_bound
  let W := max 1 (N * (Real.sqrt (Fintype.card (AnchoredIndex d ℓ)) * (b * F)))
  use W, by positivity
  intro u hu p g hp hg
  have hpre : ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm
      (anchoredPreconditionedMoment u p g)‖ ≤ W := by
    apply (Matrix.l2_opNorm_mulVec (anchoredGram u)⁻¹
    ((EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm (anchoredVectorMoment u p g))).trans
    apply (mul_le_mul (hNu u hu) (anchoredVectorMoment_norm_bound (ℓ := ℓ) u hu p g b F hb hF hp hg) (norm_nonneg _) hN.le).trans
    grind
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro γ
  exact (PiLp.norm_apply_le _ γ).trans hpre
end

section
open Matrix
/-- A regular-grid cell index, with the cube's right endpoint assigned
to the last cell. -/
def regularGridIndex (k) (hk : 0 < k) (x : ℝ) : Fin k :=
  ⟨min ⌊k * x⌋₊ (k - 1), (min_le_right _ _).trans_lt (by omega)⟩

/-- Product cell label of a covariate. -/
def regularGridCell (k) (hk : 0 < k) (x : Covariate d) : Fin d → Fin k :=
  fun i => regularGridIndex k hk (x i)

/-- The lower corner of an actual regular-grid cell. -/
def regularGridCorner (k) (c : Fin d → Fin k) : Covariate d :=
  fun i => c i / k

/-- The explicit floor-based label and corner have the claimed cell
radius, including observations on the cube's right boundary. -/
theorem regular_grid_index_radius (k hk x)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |x - regularGridIndex k hk x / k| ≤ 1 / k := by
  have hkreal : (0 : ℝ) < k := by positivity
  let m := ⌊k * x⌋₊
  have hfloor : m ≤ k * x := Nat.floor_le (by positivity)
  have hmin : ((min m (k - 1) : ℕ) : ℝ) ≤ m := by simp
  rw [abs_of_nonneg (sub_nonneg.mpr (by
    apply (div_le_iff₀ hkreal).mpr
    change min m _ ≤ x * k
    nlinarith))]
  have hsub : x - regularGridIndex k hk x / k =
      (x * k - regularGridIndex k hk x) / k := by field_simp
  rw [hsub]
  apply (div_le_div_iff_of_pos_right hkreal).mpr
  change x * k - min m _ ≤ 1
  by_cases hm : m ≤ k - 1
  · rw [min_eq_left hm]
    have hlt : k * x < m + 1 := Nat.lt_floor_add_one _
    nlinarith
  · have hm' : k - 1 ≤ m := by omega
    simp_all

/-- Every chosen cell corner belongs to the model's design cube. -/
theorem regular_grid_corner_mem_cube (k) (hk : 0 < k)
    (c) : regularGridCorner k c ∈ unitCube d := by
  intro i
  have hkreal : (0 : ℝ) < k := by positivity
  use div_nonneg (Nat.cast_nonneg _) hkreal.le
  apply (div_le_iff₀ hkreal).mpr
  simp

/-- The regular-grid radius follows directly from the covariate's cube
membership, with no assumed approximation property. -/
theorem regular_grid_cell_radius (k hk x) (hx : x ∈ unitCube d) (i) :
    |x i - regularGridCorner k (regularGridCell k hk x) i| ≤ 1 / k :=
  regular_grid_index_radius k hk _ (hx i).1 (hx i).2

theorem regular_grid_cell_measurable (k hk) :
    Measurable (regularGridCell (d := d) k hk) := by
  apply measurable_pi_iff.mpr
  intro i
  exact ((by
    let f : ℕ → Fin k := fun m => ⟨min m (k - 1), by omega⟩
    exact (measurable_of_countable f).comp (by fun_prop) : Measurable (regularGridIndex k hk))).comp (measurable_pi_apply i)
end

/-- The indexed product of Markov kernels, evaluated coordinate by coordinate. -/
def finiteProductKernel [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (κ : ι → Kernel α β) [∀ i, IsMarkovKernel (κ i)] :
    Kernel (ι → α) (ι → β) where
  toFun x := Measure.pi fun i => κ i (x i)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
        generateFrom_pi.symm isPiSystem_pi with
    | empty => simp
    | basic s hs =>
        obtain ⟨t, ht, rfl⟩ := hs
        simp_rw [Measure.pi_pi]
        exact Finset.measurable_prod Finset.univ
          fun i _ => (Kernel.measurable_coe _ (by tauto)).comp
            (measurable_pi_apply i)
    | compl s hs ih =>
        simp_rw [measure_compl hs (measure_ne_top _ _), measure_univ]
        fun_prop
    | iUnion f hd hf ih =>
        simp_rw [measure_iUnion hd hf]
        fun_prop
    | x_4 => infer_instance

instance finiteProductKernel_markov {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (κ : ι → Kernel α β) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (finiteProductKernel κ) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => κ i (x i))))⟩

theorem finiteProductKernel_apply [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (κ : ι → Kernel α β) [∀ i, IsMarkovKernel (κ i)] (x) :
    finiteProductKernel κ x = Measure.pi fun i => κ i (x i) := rfl

/-- Reassemble separate design and error vectors into coordinate pairs. -/
def pairVectors {ι α β : Type*} (z : (ι → α) × (ι → β)) : ι → α × β :=
  fun i => (z.1 i, z.2 i)

theorem pairVectors_measurable {ι α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (pairVectors (ι := ι) (α := α) (β := β)) :=
  Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      (by fun_prop)

def designVectorLaw (θ : RegressionParameter d) (n) :
    Measure (Fin n → Covariate d) := Measure.pi fun _ => designLaw θ

def conditionalErrorLaw (θ : RegressionParameter d)
    (x : Fin n → Covariate d) :=
  Measure.pi fun i => θ.errors (x i)

def conditionalErrorKernel (θ : RegressionParameter d) (n) :
    Kernel (Fin n → Covariate d) (Fin n → ℝ) :=
  finiteProductKernel fun _ => θ.errors

instance conditionalErrorKernel_markov {d : ℕ} (θ : RegressionParameter d) (n : ℕ) :
    IsMarkovKernel (conditionalErrorKernel θ n) := by
  unfold conditionalErrorKernel
  infer_instance

instance conditionalErrorLaw_probability {d n : ℕ} (θ : RegressionParameter d)
    (x : Fin n → Covariate d) : IsProbabilityMeasure (conditionalErrorLaw θ x) := by
  unfold conditionalErrorLaw
  infer_instance

/-- Reconstruct observations from the design and error vectors. -/
def samplesFromDesignErrors (θ : RegressionParameter d)
    (z : (Fin n → Covariate d) × (Fin n → ℝ)) : Fin n → Observation d :=
  fun i => (z.1 i, θ.regression (z.1 i) + z.2 i)

theorem samplesFromDesignErrors_measurable (θ : RegressionParameter d)
    (hf : Measurable θ.regression) : Measurable (samplesFromDesignErrors (n := n) θ) :=
  Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      (by fun_prop)

/-- An equality of the actual original sample measure, not an assumed conditional law. -/
theorem sampleLaw_eq_conditional_map (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (n) :
    sampleLaw θ n =
      ((designVectorLaw θ n).compProd (conditionalErrorKernel θ n)).map
        (samplesFromDesignErrors θ) := by
  let := designLaw_isProbability C θ hθ
  have hm : Measurable fun z : Covariate d × ℝ =>
      (z.1, θ.regression z.1 + z.2) :=
    measurable_fst.prodMk ((hθ.2.1.comp measurable_fst).add measurable_snd)
  have hv : Measurable fun z : Fin n → Covariate d × ℝ =>
      fun i => ((z i).1, θ.regression _ + (z i).2) :=
    Measurable.of_eval fun i => hm.comp (measurable_pi_apply i)
  unfold sampleLaw observationLaw
  rw [← Measure.pi_map_pi (by fun_prop), (by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply pairVectors_measurable (MeasurableSet.univ_pi hs),
      Measure.compProd_apply (pairVectors_measurable (MeasurableSet.univ_pi hs))]
    have hsection x :
        Prod.mk x ⁻¹' pairVectors ⁻¹' Set.univ.pi s =
          Set.univ.pi fun i => Prod.mk (x i) ⁻¹' s i := by
      rfl
    simp_rw [hsection, finiteProductKernel_apply, Measure.pi_pi]
    have lintegral_coordinate_product (f : (Fin n) → (Covariate d) → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) : ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ => designLaw θ) = ∏ i, ∫⁻ a, f i a ∂(fun _ => designLaw θ) i := by
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
        _
        (iIndepFun_pi (μ := (fun _ => designLaw θ)) (X := f) (by fun_prop))
        (by fun_prop)]
      apply Finset.prod_congr rfl
      intro i _
      exact lintegral_map' (by fun_prop) (measurable_pi_apply i).aemeasurable |>.symm.trans
        (by rw [(measurePreserving_eval (fun _ => designLaw θ) i).map_eq])
    rw [lintegral_coordinate_product
      _
      fun i => Kernel.measurable_kernel_prodMk_left (hs i)]
    simp_rw [Measure.compProd_apply (hs _)] : Measure.pi (fun i => ((fun _ => designLaw θ) i).compProd ((fun _ => θ.errors) i)) =
    ((Measure.pi (fun _ => designLaw θ)).compProd (finiteProductKernel (fun _ => θ.errors))).map pairVectors), Measure.map_map hv pairVectors_measurable]
  rfl

/-- The paper's extended-valued mean square risk is exactly the conditional loss average. -/
theorem meanSquaredRisk_conditioning (C T) (θ : RegressionParameter d) (hθ : Admissible C θ) :
    meanSquaredRisk T θ =
      ∫⁻ x, ∫⁻ u, ENNReal.ofReal
        ((T.val (samplesFromDesignErrors θ (x, u)) - θ.variance) ^ 2)
        ∂conditionalErrorLaw θ x ∂designVectorLaw θ n := by
  have sampleLaw_lintegral_conditioning (g : (Fin n → Observation d) → ℝ≥0∞) (hg : Measurable g) : ∫⁻ z, g z ∂sampleLaw θ n =
    ∫⁻ x, ∫⁻ u, g (samplesFromDesignErrors θ (x, u))
      ∂conditionalErrorLaw θ x ∂designVectorLaw θ n := by
    let := designLaw_isProbability C θ hθ
    let : IsProbabilityMeasure (designVectorLaw θ n) :=
      inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => designLaw θ)))
    have hgm : Measurable fun z =>
        g _ :=
      hg.comp (samplesFromDesignErrors_measurable θ hθ.2.1)
    rw [sampleLaw_eq_conditional_map C θ hθ,
      lintegral_map' hg.aemeasurable (samplesFromDesignErrors_measurable θ hθ.2.1).aemeasurable,
      Measure.lintegral_compProd hgm]
    rfl
  apply sampleLaw_lintegral_conditioning
  measurability

theorem conditionalErrorLaw_integral_coordinate (θ)
    (x : Fin n → Covariate d) (i) (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ u, g (u i) ∂conditionalErrorLaw θ x = ∫ a, g a ∂θ.errors (x i) := by
  have h := integral_map (μ := Measure.pi fun j => θ.errors (x j))
    (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable
  rw [(measurePreserving_eval (fun j => θ.errors (x j)) i).map_eq] at h
  exact h.symm

/-- The design law is supported on the actual cube, even before admissibility. -/
theorem designLaw_cube_ae (θ) :
    ∀ᵐ x ∂designLaw θ, x ∈ unitCube d := (ae_restrict_mem ((by
      have heq : unitCube d = Set.univ.pi fun _ => Set.Icc 0 1 := by
        grind [unitCube]
      measurability))).filter_mono (withDensity_absolutelyContinuous _
    _).ae_le

/-- All fixed-design hypotheses used by projection risk bounds follow from
admissibility for almost every vector of iid design points. -/
theorem admissible_conditional_error_facts (C θ) (hθ : Admissible C θ) (n) :
    ∀ᵐ x ∂designVectorLaw θ n,
      (∀ i, x i ∈ unitCube d) ∧
      (∀ i, MemLp (fun u => u i) 4 (conditionalErrorLaw θ x)) ∧
      iIndepFun (fun i u => u i) (conditionalErrorLaw θ x) ∧
      (∀ i, ∫ u, u i ∂conditionalErrorLaw θ x = 0) ∧
      (∀ i, ∫ u, u i ^ 2 ∂conditionalErrorLaw θ x = θ.variance) ∧
      ∀ i, ∫ u, u i ^ 4 ∂conditionalErrorLaw θ x ≤ C.fourthBound := by
  let := designLaw_isProbability C θ hθ
  have hgood : ∀ᵐ x ∂designVectorLaw θ n, ∀ i,
      x i ∈ unitCube d ∧
      Integrable (fun u => u) (θ.errors (x i)) ∧
      Integrable (fun u => u ^ 2) (θ.errors (x i)) ∧
      Integrable (fun u => u ^ 4) (θ.errors (x i)) ∧
      ∫ u : ℝ, u ∂θ.errors (x i) = 0 ∧
      ∫ u : ℝ, u ^ 2 ∂θ.errors (x i) = θ.variance ∧
      ∫ u : ℝ, u ^ 4 ∂θ.errors (x i) ≤ C.fourthBound := by
    apply eventually_all.mpr
    intro i
    exact Measure.tendsto_eval_ae_ae (μ := fun _ => designLaw θ) (i := i).eventually ((designLaw_cube_ae θ).and hθ.2.2.2.2.2.2.2)
  filter_upwards [hgood] with x hx
  refine ⟨by grind, ?_, (iIndepFun_pi (X := fun _ => id)
      (by fun_prop)), ?_, ?_, ?_⟩
  · intro i
    exact ((by
      apply (integrable_norm_rpow_iff (f := fun u => u)
        aestronglyMeasurable_id (by norm_num) (by simp)).mp
      have heq : (fun u => ‖u‖ ^ (4 : ℝ≥0∞).toReal) = fun u => u ^ 4 := by
        funext u
        calc
          _ = _ := Real.rpow_natCast _ _
          _ = |u ^ 4| := by simp
          _ = _ := by grind
      measurability : MemLp (fun u => u) 4 (θ.errors (x i)))).comp_measurePreserving
        (measurePreserving_eval _ i)
  · intro i
    rw [conditionalErrorLaw_integral_coordinate θ x i (fun u => u) measurable_id]
    grind
  · intro i
    rw [conditionalErrorLaw_integral_coordinate θ x i (fun u => u ^ 2) (by fun_prop)]
    grind
  · intro i
    rw [conditionalErrorLaw_integral_coordinate θ x i (fun u => u ^ 4) (by fun_prop)]
    grind

def responseSecondBound (C : ModelConstants d) :=
  C.holderBound ^ 2 + C.varianceUpper

def responseFourthBound (C : ModelConstants d) :=
  8 * (C.holderBound ^ 4 + C.fourthBound)

theorem responseSecondBound_pos (C : ModelConstants d) :
    0 < responseSecondBound C := by
  have hv := C.varianceLower_pos.trans C.variance_interval
  unfold responseSecondBound
  positivity

theorem responseFourthBound_pos (C : ModelConstants d) :
    0 < responseFourthBound C := by
  have h4 := lt_of_le_of_lt (sq_nonneg _) C.fourth_margin
  unfold responseFourthBound
  positivity

/-- Single-observation Tonelli disintegration for the model's actual law. -/
theorem observationLaw_lintegral_conditioning (C θ) (hθ : Admissible C θ)
    (g : Observation d → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂observationLaw θ =
      ∫⁻ x, ∫⁻ u, g (x, θ.regression x + u) ∂θ.errors x ∂designLaw θ := by
  let := designLaw_isProbability C θ hθ
  have hm : Measurable fun z : Covariate d × ℝ =>
      (z.1, θ.regression z.1 + z.2) :=
    measurable_fst.prodMk ((hθ.2.1.comp measurable_fst).add measurable_snd)
  unfold observationLaw
  rw [lintegral_map' hg.aemeasurable hm.aemeasurable]
  exact Measure.lintegral_compProd (hg.comp hm)

/-- Single-observation Bochner disintegration, with integrability explicit. -/
theorem observationLaw_integral_conditioning
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C θ) (hθ : Admissible C θ)
    (g : Observation d → E) (hg : Integrable g (observationLaw θ)) :
    ∫ z, g z ∂observationLaw θ =
      ∫ x, ∫ u, g (x, θ.regression x + u) ∂θ.errors x ∂designLaw θ := by
  let := designLaw_isProbability C θ hθ
  have hm : Measurable fun z : Covariate d × ℝ =>
      (z.1, θ.regression z.1 + z.2) :=
    measurable_fst.prodMk ((hθ.2.1.comp measurable_fst).add measurable_snd)
  unfold observationLaw at hg ⊢
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
  exact Measure.integral_compProd (hg.comp_measurable hm)

/-- A shift of an unbounded fourth-integrable error is fourth integrable. -/
theorem integrable_shift_fourth (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f) (h4 : Integrable (fun u => u ^ 4) μ) :
    Integrable (fun u => (f + u) ^ 4) μ := by
  have hd : Integrable (fun u => 8 * (f ^ 4 + u ^ 4)) μ :=
    by fun_prop
  apply hd.mono' ((measurable_const.add measurable_id).pow_const 4).aestronglyMeasurable
  filter_upwards [] with u
  change ‖(f + u) ^ 4‖ ≤ 8 * (f ^ 4 + u ^ 4)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hp := (show Even 4 by decide).add_pow_le (a := f) (b := u)
  grind

theorem integral_shift_fourth_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f H B) (_hH : 0 ≤ H) (hf : |f| ≤ H)
    (h4 : Integrable (fun u => u ^ 4) μ)
    (hB : ∫ u : ℝ, u ^ 4 ∂μ ≤ B) :
    ∫ u : ℝ, (f + u) ^ 4 ∂μ ≤ 8 * (H ^ 4 + B) := by
  have hd : Integrable (fun u => 8 * (f ^ 4 + u ^ 4)) μ :=
    by fun_prop
  have hmono := by
    apply integral_mono (integrable_shift_fourth μ f h4) hd
    intro u
    have hp := (show Even 4 by decide).add_pow_le (a := f) (b := u)
    grind
  have hf4 : f ^ 4 ≤ H ^ 4 := by
    calc _ = |f| ^ 4 := by grind
         _ ≤ _ := by gcongr
  rw [integral_const_mul, integral_add (integrable_const _) h4] at hmono
  simp at hmono
  nlinarith

/-- Arbitrary nonnegative design weights may localize the response fourth moment. -/
theorem observationLaw_weighted_fourth_le (C θ) (hθ : Admissible C θ)
    (w : Covariate d → ℝ≥0∞) (hw : Measurable w) :
    ∫⁻ z, w z.1 * ENNReal.ofReal (z.2 ^ 4) ∂observationLaw θ ≤
      ENNReal.ofReal (responseFourthBound C) * ∫⁻ x, w x ∂designLaw θ := by
  rw [observationLaw_lintegral_conditioning C θ hθ
    _
    (by fun_prop)]
  calc
    _ ≤ ∫⁻ x, w x * ENNReal.ofReal (responseFourthBound C) ∂designLaw θ := by
      apply lintegral_mono_ae
      filter_upwards [(by
        filter_upwards [designLaw_cube_ae θ, hθ.2.2.2.2.2.2.2] with x hx hm
        exact ⟨integrable_shift_fourth _ _ hm.2.2.1,
          integral_shift_fourth_le _ _ _ _ C.holderBound_pos.le
            (admissible_regression_value_bound C θ hθ x hx) hm.2.2.1 hm.2.2.2.2.2⟩ : ∀ᵐ x ∂designLaw θ,
        Integrable (fun u => (θ.regression x + u) ^ 4) (θ.errors x) ∧
        ∫ u : ℝ, (θ.regression x + u) ^ 4 ∂θ.errors x ≤ responseFourthBound C)] with x hx
      rw [lintegral_const_mul _
         (by fun_prop)]
      gcongr
      rw [← ofReal_integral_eq_lintegral_ofReal hx.1
        (Eventually.of_forall fun u => by positivity)]
      exact ENNReal.ofReal_mono hx.2
    _ = _ := by rw [lintegral_mul_const _ hw, mul_comm]

/-- The observed covariate has exactly the original design marginal. -/
theorem observationLaw_fst_measurePreserving (C θ) (hθ : Admissible C θ) :
    MeasurePreserving (Prod.fst : Observation d → Covariate d)
      (observationLaw θ) (designLaw θ) := by
  let := designLaw_isProbability C θ hθ
  refine ⟨measurable_fst, ?_⟩
  have hm : Measurable fun z : Covariate d × ℝ =>
      (z.1, θ.regression z.1 + z.2) :=
    measurable_fst.prodMk ((hθ.2.1.comp measurable_fst).add measurable_snd)
  unfold observationLaw
  rw [Measure.map_map measurable_fst hm]
  exact Measure.fst_compProd _ θ.errors

theorem observationLaw_response_fourth_integrable (C θ) (hθ : Admissible C θ) :
    Integrable (fun z : Observation d => z.2 ^ 4) (observationLaw θ) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have heq : (fun z : Observation d => ‖z.2 ^ 4‖ₑ) =
      fun z => ENNReal.ofReal (z.2 ^ 4) := by
    funext z
    exact Real.enorm_of_nonneg (by positivity)
  rw [heq]
  exact lt_of_le_of_lt ((by
    let := designLaw_isProbability C θ hθ
    simpa using observationLaw_weighted_fourth_le C θ hθ (fun _ => 1) measurable_const)) ENNReal.ofReal_lt_top

theorem observationLaw_response_memLp_two (C θ) (hθ : Admissible C θ) :
    MemLp (Prod.snd : Observation d → ℝ) 2 (observationLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  exact ((by
    apply (integrable_norm_rpow_iff
      measurable_snd.aestronglyMeasurable (by norm_num) (by simp)).mp
    have heq : (fun z : Observation d => ‖z.2‖ ^ (4 : ℝ≥0∞).toReal) =
        fun z => z.2 ^ 4 := by
      funext z
      calc
        _ = _ := Real.rpow_natCast _ _
        _ = |z.2 ^ 4| := by simp
        _ = _ := by grind
    grind [observationLaw_response_fourth_integrable] : MemLp (Prod.snd : Observation d → ℝ) 4 (observationLaw θ))).mono_exponent (by norm_num)

theorem observationLaw_localized_fourth_integral_le (C θ) (hθ : Admissible C θ)
    (A) (hA : MeasurableSet A) :
    ∫ z, (Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 4) z
      ∂observationLaw θ ≤ responseFourthBound C * (designLaw θ).real A := by
  have hh : ∫⁻ z, ENNReal.ofReal
    ((Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 4) z)
    ∂observationLaw θ ≤ ENNReal.ofReal (responseFourthBound C) * designLaw θ A := by
    have hh := observationLaw_weighted_fourth_le C θ hθ
      (A.indicator fun _ => 1) (measurable_const.indicator hA)
    have heq : (fun z : Observation d => A.indicator (fun _ => 1) z.1 *
        ENNReal.ofReal (z.2 ^ 4)) = fun z => ENNReal.ofReal
        ((Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 4) z) := by
      funext z
      by_cases hz : z.1 ∈ A <;> simp [hz]
    simp_all
  rw [← ofReal_integral_eq_lintegral_ofReal ((observationLaw_response_fourth_integrable C θ hθ).indicator
    (measurable_fst hA)) (Eventually.of_forall fun z => Set.indicator_nonneg fun _ _ => by positivity _)] at hh
  have hb := responseFourthBound_pos C
  let := designLaw_isProbability C θ hθ
  have heq : ENNReal.ofReal (responseFourthBound C) * designLaw θ A =
      ENNReal.ofReal (responseFourthBound C * (designLaw θ).real A) := by
    rw [ENNReal.ofReal_mul hb.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (designLaw θ) A)]
  simp_all

theorem observationLaw_localized_response_energy_le (C θ) (hθ : Admissible C θ)
    (A) (hA : MeasurableSet A) :
    ∫ z, (Prod.fst ⁻¹' A).indicator
      (fun z : Observation d => (1 + |z.2|) ^ 2) z ∂observationLaw θ ≤
      2 * (1 + responseSecondBound C) * (designLaw θ).real A := by
  let := observationLaw_isProbability C θ hθ
  have hi : Integrable (fun z : Observation d => (1 + |z.2|) ^ 2)
      _ := ((memLp_const (1 : ℝ)).add (observationLaw_response_memLp_two C θ hθ).norm).integrable_sq
  have hd : Integrable (fun z : Observation d => 2 * (1 + z.2 ^ 2))
      _ :=
    ((integrable_const _).add
      (observationLaw_response_memLp_two C θ hθ).integrable_sq).const_mul 2
  have hb := integral_mono (hi.indicator (measurable_fst hA))
    (hd.indicator (measurable_fst hA)) fun z => by
      apply Set.indicator_le_indicator
      have hab := sq_nonneg (1 - |z.2|)
      nlinarith [sq_abs z.2]
  have heq : ((Prod.fst ⁻¹' A).indicator
      fun z => 2 * (1 + z.2 ^ 2)) =
      fun z => 2 * ((Prod.fst ⁻¹' A).indicator (fun _ => 1) z +
        (Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 2) z) := by
    funext z
    by_cases hz : z.1 ∈ A <;> simp [hz]
  rw [heq, integral_const_mul,
    integral_add ((integrable_const (1 : ℝ)).indicator (measurable_fst hA))
      ((observationLaw_response_memLp_two C θ hθ).integrable_sq.indicator
        (measurable_fst hA))] at hb
  have hI : ∫ z, (Prod.fst ⁻¹' A).indicator (fun _ => 1) z
      ∂observationLaw θ = (designLaw θ).real A := by
    rw [integral_indicator_const _ (measurable_fst hA)]
    simp
    exact (observationLaw_fst_measurePreserving C θ hθ).measureReal_preimage
      hA.nullMeasurableSet
  have hb2 : ∫ z, (Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 2) z
    ∂observationLaw θ ≤ responseSecondBound C * (designLaw θ).real A := by
    have hh : ∫⁻ z, ENNReal.ofReal
      ((Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 2) z)
      ∂observationLaw θ ≤ ENNReal.ofReal (responseSecondBound C) * designLaw θ A := by
      have hh : ∫⁻ z, (A.indicator fun _ => 1) z.1 * ENNReal.ofReal (z.2 ^ 2) ∂observationLaw θ ≤
        ENNReal.ofReal (responseSecondBound C) * ∫⁻ x, (A.indicator fun _ => 1) x ∂designLaw θ := by
        rw [observationLaw_lintegral_conditioning C θ hθ
          _
          (by fun_prop)]
        calc
          _ ≤ ∫⁻ x, (A.indicator fun _ => 1) x * ENNReal.ofReal (responseSecondBound C) ∂designLaw θ := by
            apply lintegral_mono_ae
            filter_upwards [(by
              filter_upwards [designLaw_cube_ae θ, hθ.2.2.2.2.2.2.2] with x hx hm
              have h2 : MemLp (fun u => u) 2 _ :=
                (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hm.2.1
              have heq := response_second_moment_of_centered_error h2 hm.2.2.2.1 hm.2.2.2.2.1
                (θ.regression x)
              refine ⟨((memLp_const (θ.regression x)).add h2).integrable_sq, heq, ?_⟩
              rw [heq]
              have hf := admissible_regression_value_bound C θ hθ x hx
              exact add_le_add (by
                calc _ = |θ.regression x| ^ 2 := by simp
                     _ ≤ _ := by gcongr) hθ.2.2.2.2.2.2.1 : ∀ᵐ x ∂designLaw θ,
              Integrable (fun u => (θ.regression x + u) ^ 2) (θ.errors x) ∧
              ∫ u : ℝ, (θ.regression x + u) ^ 2 ∂θ.errors x =
                θ.regression x ^ 2 + θ.variance ∧
              ∫ u : ℝ, (θ.regression x + u) ^ 2 ∂θ.errors x ≤ responseSecondBound C)] with x hx
            rw [lintegral_const_mul _
               (by fun_prop)]
            gcongr
            rw [← ofReal_integral_eq_lintegral_ofReal hx.1
              (Eventually.of_forall fun u => by positivity)]
            exact ENNReal.ofReal_mono hx.2.2
          _ = _ := by rw [lintegral_mul_const _ (measurable_const.indicator hA), mul_comm]
      have heq : (fun z : Observation d => A.indicator (fun _ => 1) z.1 *
          ENNReal.ofReal (z.2 ^ 2)) = fun z => ENNReal.ofReal
          ((Prod.fst ⁻¹' A).indicator (fun z : Observation d => z.2 ^ 2) z) := by
        funext z
        by_cases hz : z.1 ∈ A <;> simp [hz]
      simp_all
    rw [← ofReal_integral_eq_lintegral_ofReal ((observationLaw_response_memLp_two C θ hθ).integrable_sq.indicator
      (measurable_fst hA)) (Eventually.of_forall fun z => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)] at hh
    have hb := responseSecondBound_pos C
    let := designLaw_isProbability C θ hθ
    have heq : ENNReal.ofReal (responseSecondBound C) * designLaw θ A =
        ENNReal.ofReal (responseSecondBound C * (designLaw θ).real A) := by
      rw [ENNReal.ofReal_mul hb.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (designLaw θ) A)]
    simp_all
  nlinarith

end NearlyMinimax
