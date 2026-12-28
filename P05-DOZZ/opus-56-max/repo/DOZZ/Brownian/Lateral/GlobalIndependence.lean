module

public import DOZZ.Brownian.Reflection.WitnessIndependence
public import DOZZ.Brownian.ReflectionJointInputLaw
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.ConditionedFDDUniqueness
import DOZZ.Brownian.LateralUnitBlock.LateralInverse
import DOZZ.Brownian.Coupling.VectorMarkov
public import DOZZ.Brownian.LateralTranslation
public import DOZZ.Brownian.LastExitReferenceKernel
public import DOZZ.Brownian.Williams.ThinBand
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Brownian.Lateral.LocalWickIdentification
public import Mathlib.Analysis.SpecificLimits.Basic
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DOZZ.Proofs

/-- A visit to `-c` strictly after deterministic time `t`. -/
def negativeLevelHitAfter (t : ℝ≥0) (c : ℝ) : Set BrownianPath :=
  {p | ∃ u : ℝ≥0, t < u ∧ p u = -c}

/-- For every positive barrier, the conditioned path hits the level and has no visits arbitrarily
late, almost surely. These are exactly the path hypotheses required by the dyadic last-exit limit. -/
theorem ae_negativeConditionedLevelHitSet_nonempty_bddAbove {ν : ℝ} {P B : Measure BrownianPath} [SFinite B] (hP : IsNegativeConditionedBrownianLaw ν P) (hB : IsBrownianReal (fun t p => p t) B) (hν : 0 < ν) {c : ℝ≥0} (hc : 0 < (c : ℝ)) :
    ∀ᵐ p ∂P,
      ({u  | p u = -(c : ℝ)}).Nonempty ∧
        BddAbove {u  | p u = -(c : ℝ)} := by
  let  := hP.2.1
  let low n : Set BrownianPath :=
    {p | - p (n + 1 : ℕ)  ≤ c}
  let emptyHit : Set BrownianPath :=
    {p | ¬ ({u  | p u = -c}).Nonempty}
  let badStart : Set BrownianPath := {p | p 0 ≠ 0}
  have hstartReal : P.real badStart = 0 := by
    rw [measureReal_def, show P badStart = 0 by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hP.2.2.1] with p hp0
        grind]
    simp
  have hemptySubset n : emptyHit ⊆ low n ∪ badStart := by
    intro p hpempty
    by_cases hp0 : p 0 = 0
    · by_cases hlow : p ∈ low n
      · grind
      · let f (u : ℝ≥0) := -p u
        obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc
            (f := f) zero_le
           p.continuous.neg.continuousOn  ⟨by linarith, (show c < - p (n + 1 : ℕ)  by grind).le⟩
        have hhit : p u = -(c : ℝ) := by
          grind
        tauto
    grind
  have hemptyBound n : P.real emptyHit ≤ P.real (low n) := (measureReal_mono (hemptySubset n)).trans ((measureReal_union_le _ _).trans_eq (by grind))
  have hemptyAE  :=
    measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff (by simp)).1 (tendsto_nhds_unique tendsto_const_nhds (tendsto_of_tendsto_of_tendsto_of_le_of_le'
                                                                                                                                  tendsto_const_nhds
                                                                                                                                  ((conditionedPositiveStateAt_measureReal_Iic_tendsto_zero_atTop (c := c) hP hν hc).comp ((tendsto_natCast_atTop_atTop :
                                                                                                                                                         Tendsto _ atTop atTop).comp
                                                                                                                                                           (tendsto_add_atTop_nat 1)))
                                                                                                                                  (by simp)
                                                                                                                                  (Filter.Eventually.of_forall hemptyBound))))
  have hunboundedBound n :
      P.real  {p | ¬ BddAbove {u  | p u = -c}}  ≤
        P.real (negativeLevelHitAfter _ c) := measureReal_mono (by
                                                      intro p hp
                                                      by_contra hnot
                                                      have hbdd  :=
                                                        (brownianPath_levelHits_bddAbove_iff p c).2 ⟨n + 1, by assumption⟩
                                                      grind) (by simp)
  have hunbounded  :=
    (measureReal_eq_zero_iff (by simp)).1 (tendsto_nhds_unique tendsto_const_nhds
                                                        (tendsto_of_tendsto_of_tendsto_of_le_of_le'
                                                           tendsto_const_nhds
                                                           (by
      have hbound n : P.real (negativeLevelHitAfter (n + 1 : ℕ) (c : ℝ)) ≤ 1 - P.real (conditionedPositiveFutureRationalAvoidance (n + 1 : ℕ) c) := by
          let  := hP.2.1
          have hsubset : negativeLevelHitAfter (n + 1 : ℕ) c ⊆
              (conditionedPositiveFutureRationalAvoidance (n + 1 : ℕ) c)ᶜ ∪
                conditionedPositiveFutureAvoidanceTouchEvent (n + 1 : ℕ) c := by
            intro p hp
            by_cases hpavoid : p ∈ conditionedPositiveFutureRationalAvoidance (n + 1 : ℕ) c
            · right
              apply conditionedPositiveFutureAvoidance_hit_implies_touch <;> assumption
            grind
          exact (measureReal_mono hsubset).trans ((measureReal_union_le _ _).trans_eq (by rw [(measureReal_eq_zero_iff (by simp)).2 (conditionedPositiveFutureAvoidanceTouchEvent_measure_zero (t := (n + 1 : ℕ)) (c := c) hP hν hc hB (by positivity)), add_zero, measureReal_compl (by exact MeasurableSet.iInter (measurableSet_conditionedPositiveFutureAvoidanceCoordinate (n + 1 : ℕ) c)), probReal_univ]))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds
        (by
          simpa using
             (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub ((show Tendsto (fun t : ℝ≥0 => P.real (conditionedPositiveFutureRationalAvoidance t c)) atTop (𝓝 1) by
              apply (show Tendsto (fun t : ℝ≥0 => ∫ p, lastExitAvoidanceFactor ν c (-(p t)) ∂P) atTop (𝓝 1) by
                  let  := hP.2.1
                  have hfactorBound x : 0 ≤ lastExitAvoidanceFactor ν (↑c) x ∧ lastExitAvoidanceFactor ν (↑c) x ≤ 1 := by
                      by_cases hcy : (↑c) < x
                      · have hnumExp : Real.exp (-2 * ν * (x - (↑c))) < 1 := by
                          apply Real.exp_lt_one_iff.mpr
                          nlinarith
                        have hdenExp : Real.exp (-2 * ν * x) < 1 := by
                          apply Real.exp_lt_one_iff.mpr
                          nlinarith
                        have hden : 0 < 1 - Real.exp (-2 * ν * x) := by linarith
                        have harg : -2 * ν * x ≤ -2 * ν * (x - (↑c)) := by
                          nlinarith
                        rw [show lastExitAvoidanceFactor ν _ x =
                            (1 - Real.exp (-2 * ν * (x - (↑c)))) /
                              (1 - Real.exp (-2 * ν * x)) by grind [lastExitAvoidanceFactor, conditionedH, hν.ne']]
                        exact ⟨ div_nonneg (show 0 < 1 - Real.exp _ by linarith).le hden.le , (div_le_one hden).2 (by gcongr)⟩
                      simp [lastExitAvoidanceFactor, hcy]
                  have hX (t : ℝ≥0) : Measurable (fun p : BrownianPath => -(p t)) :=
                    (ContinuousMap.measurable_eval t).neg
                  have hInt (t : ℝ≥0) : Integrable
                      (fun p : BrownianPath => lastExitAvoidanceFactor ν c (-(p t))) P := by
                    apply Integrable.mono' (integrable_const (1 : ℝ))
                      (((measurable_lastExitAvoidanceFactor ν c).comp (hX t)).aestronglyMeasurable)
                    filter_upwards [] with p
                    simp_all [abs_of_nonneg (hfactorBound _).1]
                  have hIntegralBound (t : ℝ≥0) :
                      0 ≤ (∫ p, lastExitAvoidanceFactor ν c _ ∂P) ∧
                      (∫ p, lastExitAvoidanceFactor ν c _ ∂P) ≤ 1 := ⟨integral_nonneg fun p => (hfactorBound (-(p t))).1, (integral_mono (hInt t) (integrable_const 1)
                                                                               fun p => (hfactorBound _).2).trans_eq (by simp)⟩
                  have hsmall (M : ℝ) hM  :=
                    conditionedPositiveStateAt_measureReal_Iic_tendsto_zero_atTop (c := M) hP hν hM
                  apply tendsto_order.2
                  constructor
                  · intro a ha
                    have hε : 0 < (1 - a) / 2 := by linarith
                    filter_upwards [(show ∀ ε : ℝ, 0 < ε → ∀ᶠ t  in atTop,
                      1 - ε ≤ ∫ p, lastExitAvoidanceFactor ν c (-(p t)) ∂P by
                        intro ε hε
                        let δ  := ε / 2
                        have hδ : 0 < δ := by positivity
                        obtain ⟨M₀, hM₀⟩ := (eventually_atTop.1 ((lastExitAvoidanceFactor_tendsto_one_atTop (ν := ν) (c := c) hν).eventually (Ioi_mem_nhds (by linarith)) : ∀ᶠ y  in atTop,
                            1 - δ < lastExitAvoidanceFactor ν c y))
                        let M  := max M₀ (max c 1)
                        have hM : 0 < M := by positivity
                        filter_upwards [(hsmall M hM).eventually (Iio_mem_nhds hδ)] with t ht
                        have hA : MeasurableSet {p : BrownianPath | _ ≤ M} :=
                          measurableSet_le (hX t) measurable_const
                        let f (p : BrownianPath) := 1 - lastExitAvoidanceFactor ν c (-(p t))
                        let g (p : BrownianPath) := ({p  | -(p t) ≤ M}).indicator (fun _ => (1 : ℝ)) p + δ
                        have hf : Integrable f P := by
                          fun_prop
                        have hg : Integrable g P := by
                          fun_prop
                        have hbound : ∫ p, f p ∂P ≤ P.real {p | -(p t) ≤ M} + δ := ((integral_mono hf hg (by
                            intro p
                            by_cases hp : -(p t) ≤ M
                            · have hnonneg := (hfactorBound (-(p t))).1
                              simp [f, g, hp]
                              linarith
                            · have hgt  := lt_of_not_ge hp
                              have hlarg := hM₀ _ (le_trans (le_max_left _ _) hgt.le)
                              simp [f, g, hp]
                              linarith)).trans_eq (by
                                                                       rw [integral_add (by fun_prop)
                                                                       (integrable_const δ)])).trans_eq (by simp_all)
                        have htotal : ∫ p, f p ∂P =
                            1 - ∫ p, lastExitAvoidanceFactor ν c (-(p t)) ∂P := rfl.trans ((integral_sub (integrable_const 1) (hInt t)).trans (by simp))
                        grind) _ hε] with t ht
                    linarith
                  · intro a ha
                    have hε : 0 < a - 1 := by linarith
                    filter_upwards [(fun ε hε => Filter.Eventually.of_forall fun t => by
                                             linarith [(hIntegralBound t).2] : ∀ ε : ℝ, 0 < ε → ∀ᶠ t  in atTop,
                      (∫ p, lastExitAvoidanceFactor ν c _ ∂P) < 1 + ε) _ hε] with t ht
                    linarith).congr'
              filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
              exact (show P.real _ = ∫ p, lastExitAvoidanceFactor ν _ (conditionedPositiveStateAt t p) ∂P by
                  let  := hP.2.1
                  let E := conditionedPositiveFutureRationalAvoidance t c
                  have hE : MeasurableSet E := MeasurableSet.iInter (measurableSet_conditionedPositiveFutureAvoidanceCoordinate t c)
                  have hfactorization := conditionedPositiveHistory_avoidance_shift_setIntegral (B := B) (t := t) (c := c) (C := Set.univ) (A := Set.univ) hP hν hc hB ht MeasurableSet.univ MeasurableSet.univ
                  have hleft :
                      (∫ p in Set.univ,
                        E.indicator (fun p => lastExitShiftedFutureTest c Set.univ
                          (conditionedPositiveFutureRationalEvals t p)) p ∂P) = P.real E := by
                    simp_all [lastExitShiftedFutureTest]
                  have hmass p :
                      lastExitAvoidanceFactor ν c (conditionedPositiveStateAt t p) *
                        (brownianUpperConditionedReferenceFutureKernel B ν hν
                          (conditionedPositiveStateAt t p - c)).real Set.univ =
                        lastExitAvoidanceFactor ν c (conditionedPositiveStateAt t p) := by
                    by_cases hcx : c < conditionedPositiveStateAt t p
                    · have hx  := sub_pos.mpr hcx
                      have  :=
                        isProbabilityMeasure_brownianBelowConditionedLaw B ν (conditionedPositiveStateAt t p - c) hν hx hB
                      have : IsProbabilityMeasure
                          (brownianUpperConditionedReferenceFutureKernel B ν hν
                            (conditionedPositiveStateAt t p - c)) := by
                        rw [brownianUpperConditionedReferenceFutureKernel_apply_conditioned
                          B ν (conditionedPositiveStateAt t p - c) hν hx]
                        infer_instance
                      simp
                    simp [lastExitAvoidanceFactor, hcx]
                  aesop).symm).comp ((tendsto_natCast_atTop_atTop :
                                                                                                             Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop).comp
                                                                                                               (tendsto_add_atTop_nat 1))) )
        (by simp)
        (Filter.Eventually.of_forall hbound))
                                                           (by simp)
                                                           (Filter.Eventually.of_forall hunboundedBound)))
  aesop

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} [MeasurableSpace E]
  {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (γ : ℝ)
  (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
  (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) (hγ : 0 < γ) (hγ2 : γ < 2)
  {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M)

/-- Restriction to a fixed measurable set is measurable on the space of measures. -/
theorem measurable_measure_restrict {S : Set E} (hS : MeasurableSet S) :
    Measurable  fun μ : Measure E => μ.restrict S  := by
  apply Measure.measurable_of_measurable_coe
  intro T hT
  rw [funext  fun μ => Measure.restrict_apply hT ]
  exact Measure.measurable_coe (hT.inter hS)

/-- An increasing measurable chart exhaustion preserves independence of an entire
random measure, provided the measure is supported on the exhausted region. -/
theorem indepFun_measure_of_restrict_exhaustion {F : Type*} [MeasurableSpace F] [IsProbabilityMeasure P] {A : Ω → F} (hA : Measurable A) {N : Ω → Measure E} (hN : Measurable N) {U : ℕ → Set E} (hU : ∀ n, MeasurableSet (U n)) (hmono : Monotone U) (hsupport : ∀ ω, (N ω).restrict (⋃ n, U n) = N ω) (hindep : ∀ n, IndepFun A (fun ω => (N ω).restrict (U n)) P) :
    IndepFun A N P := by
  let m (n : ℕ) := (inferInstance : MeasurableSpace (Measure E)).comap fun ω => (N ω).restrict (U n)
  have hm : Monotone m := by
    intro n k hnk
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      _ (measurable_measure_restrict (hU n))
    funext ω
    exact (Measure.restrict_restrict_of_subset (hmono hnk)).symm
  have hle n : m n ≤ _ := ((measurable_measure_restrict (hU n)).comp hN).comap_le
  apply (IndepFun_iff ..).mpr
  intro S T hS hT
  simpa only [inter_comm, mul_comm] using ((Indep_iff _ _ P).mp (by
      apply indep_iSup_of_monotone
      · intro n
        exact (IndepFun_iff_Indep ..).mp (hindep n).symm
      · assumption
      · exact hA.comap_le
      assumption) T S ((show @Measurable Ω _ (⨆ n, m n) _ N by
      apply Measure.measurable_of_measurable_coe
      intro S hS
      have hcoord : ∀ n, @Measurable Ω _ (⨆ k, m k) _
          _ := fun n => ((Measure.measurable_coe hS).comp
                                                    (comap_measurable _)).mono (le_iSup m n) le_rfl
      rw [show (fun ω => N ω S) = fun ω => ⨆ n, (N ω).restrict _ S by
          funext ω
          exact (congrArg (fun μ  => μ S) (hsupport ω).symm).trans (Measure.restrict_iUnion_apply_eq_iSup hmono.directed_le hS)]
      fun_prop).comap_le T hT) hS)

/-- Radii for a countable increasing exhaustion of the punctured plane. -/
def originLateralChartRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Every exhaustion radius is strictly positive. -/
theorem originLateralChartRadius_pos (n : ℕ) : 0 < originLateralChartRadius n :=
  one_div_pos.mpr (by positivity)

/-- The exhaustion radii decrease with their index. -/
theorem originLateralChartRadius_antitone : Antitone originLateralChartRadius := fun n k hnk => one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- The increasing charts cover exactly the punctured plane. -/
theorem originLateralChart_exhaustion :
     ⋃ n, originLateralChart (originLateralChartRadius n)  = ({0})ᶜ := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, hx⟩
    grind [originLateralChart_ne_zero, originLateralChartRadius_pos]
  · intro hx
    have hxpos  := norm_pos_iff.mpr hx
    have ht : Tendsto (fun n  => 2 * originLateralChartRadius n) atTop (𝓝 0) := by
      simpa only [originLateralChartRadius, mul_zero] using
        tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).2 _ hxpos).exists
    exact mem_iUnion.mpr ⟨n, hn⟩

/-- Removing the radial factor from a finite measure is jointly measurable in the
charge, continuous radial path and finite measure. -/
theorem measurable_originRadialRemovedGMC_finite :
    Measurable  fun p : (ℝ × TwoSidedPath) × FiniteMeasure ℂ =>
      (p.2 : Measure ℂ).withDensity (lateralRadialWeight p.1.1 p.1.2)  := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hi : Measurable  fun p : _ × ℂ =>
      S.indicator _ p.2  :=
    measurable_lateralRadialWeight.indicator (hS.preimage measurable_snd)
  have hm := measurable_lintegral_finiteMeasure_parameter hi
  measurability

/-- The actual radial-removed plane GMC is measurable up to a null event. -/
theorem originRadialRemovedGMC_aemeasurable {A : Ω → TwoSidedPath} (hA : AEMeasurable A P) (hMm : AEMeasurable M P) (hMf : ∀ ω, IsFiniteMeasure (M ω)) :
    AEMeasurable (fun ω => (M ω).withDensity (lateralRadialWeight γ (A ω))) P := by
  let N : Ω → FiniteMeasure ℂ := fun ω => ⟨M ω, hMf ω⟩
  change AEMeasurable ((fun p : (ℝ × TwoSidedPath) × FiniteMeasure ℂ =>
      (p.2 : Measure ℂ).withDensity (lateralRadialWeight p.1.1 p.1.2)) ∘
    fun ω => ((γ, _), N ω)) P
  exact measurable_originRadialRemovedGMC_finite.comp_aemeasurable ((aemeasurable_const.prodMk hA).prodMk (@AEMeasurable.subtype_mk Ω _ _ _ M P hMm _ hMf))

/-- The removal weight vanishes at the origin, on every radial path. -/
theorem originRadialRemovedGMC_origin (A : TwoSidedPath) (M : Measure ℂ) :
    M.withDensity (lateralRadialWeight γ A) {0} = 0 := by
  simp [lateralRadialWeight]

include hX hc hm hcont hγ hγ2 hM

/-- Each actual chart restriction of the radial-removed GMC is independent of the
entire radial path, by the local measure identification. -/
theorem originRadialRemovedGMC_restrict_indep {ρ : ℝ} (hρ : 0 < ρ) :
    IndepFun (originRadialPath Xc) (fun ω =>
      ((M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))).restrict
        (originLateralChart ρ)) P := by
  obtain ⟨N, _, hi, heq⟩ := exists_originLateralChartGMC_radial_removed_identity P hX hc hm hρ hcont hγ hγ2 hM
  exact hi.congr (by simp) heq

/-- Chart independence assembles to independence of the full actual plane measure,
using its exact zero mass at the excluded origin. -/
theorem originRadialRemovedGMC_indep :
    IndepFun (originRadialPath Xc)
      (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) P := by
  let  := hX.1
  let A := originRadialPath Xc
  have hA  := originRadialPath_aemeasurable hc hcont
  obtain ⟨N, hNm, hN0, hNF⟩ :=  show ∃ N , Measurable N ∧ (∀ ω, (N ω).restrict  {0} ᶜ = N ω) ∧ N =ᵐ[P]  fun ω => (M ω).withDensity (lateralRadialWeight γ (A ω))  by
      let F (ω : Ω) := (M ω).withDensity (lateralRadialWeight γ (A ω))
      have hF  := originRadialRemovedGMC_aemeasurable γ hA (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM) hM.1
      refine ⟨fun ω => (hF.mk ..).restrict _, (measurable_measure_restrict (measurableSet_singleton (0 : ℂ)).compl).comp hF.measurable_mk, ?_, ?_⟩
      · intro ω
        exact Measure.restrict_restrict_of_subset subset_rfl
      · filter_upwards [hF.ae_eq_mk] with ω hω
        change _ = F ω
        rw [← hω]
        apply Measure.restrict_eq_self_of_ae_mem
        rw [ae_iff, show {x  | x ∉ ({0} : Set ℂ)ᶜ} = {0} by simp]
        exact originRadialRemovedGMC_origin .. 
  exact (show IndepFun _ N P by
      apply indepFun_measure_of_restrict_exhaustion hA.measurable_mk hNm (fun n => (isOpen_originLateralChart _).measurableSet) fun _ _ h => originLateralChart_antitone _ (originLateralChartRadius_antitone h)
      · grind [originLateralChart_exhaustion]
      · intro n
        apply (originRadialRemovedGMC_restrict_indep hX hc γ hm hcont hγ hγ2 hM (originLateralChartRadius_pos n)).congr hA.ae_eq_mk
        filter_upwards [hNF] with ω hω
        grind).congr hA.ae_eq_mk.symm hNF

/-- The actual polar projection is independent of the entire radial path. -/
theorem lateralProjectedGMC_indep :
    IndepFun (originRadialPath Xc)
      (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) P := (originRadialRemovedGMC_indep hX hc γ hm hcont hγ hγ2 hM).comp measurable_id (by fun_prop)

omit hc hm hcont

omit hX hγ hγ2 hM in
/-- Equal restrictions on every exhaustion chart determine measures which vanish at
the excluded origin. This is the deterministic reconstruction used for whole-law transport. -/
theorem originRadialRemovedGMC_eq_of_chart_restrictions (μ ν : Measure ℂ)
    (hμ : μ {0} = 0) (hν : ν {0} = 0)
    (hchart : ∀ n, μ.restrict (originLateralChart (originLateralChartRadius n)) =
      ν.restrict (originLateralChart (originLateralChartRadius n))) : μ = ν := by
  have heq  :=
    Measure.restrict_iUnion_congr.mpr hchart
  rw [originLateralChart_exhaustion, show μ.restrict _ = μ by
      apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff]
      simp_all, show ν.restrict _ = ν by
      apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff]
      simp_all] at heq
  assumption

/-- Every actual field/GMC pair supplies the complete source-projection predicate
`DOZZ.IsSourceLateralProjection`, including full radial-path independence.
Stationarity, reflection and intensity are additional clauses of `IsLateralGMCOf`
and are not assumed here. -/
theorem equatorGFF_exists_sourceLateralProjection :
    ∃ Xc ,
      IsCircleAverage P X Xc ∧
      Measurable (fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) ∧
      IsSourceLateralProjection P X γ M
        (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) ∧
       ∀ᵐ ω ∂P, ∀ a b ,
        lateralProjectedGMC γ (originRadialPath Xc ω) (M ω) (Icc a b) < ⊤  := by
  obtain ⟨Xc0, hc0, _⟩ := hM.2
  obtain ⟨Xc, hc, hm, hcont, _⟩ := exists_continuous_circleAverage hX hc0
  have hcont := ae_of_all P hcont
  let A := originRadialPath Xc
  have hA := originRadialPath_aemeasurable hc hcont
  have hB := originRadialPath_isBrownian hX hc hcont
  refine ⟨Xc, hc, hm, hcont, ?_, ae_lateralProjectedGMC_interval_ne_top   A hM.1⟩
  refine ⟨hX, hM, A, ⟨Xc, hc, ?_⟩, hA,
    originRadialPath_zero_ae hc hcont, hB.1, hB.2,
    originRadialPath_halves_indep hX hc hcont, lateralProjectedGMC_aemeasurable  hA (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM) hM.1, lateralProjectedGMC_indep hX hc γ hm hcont hγ hγ2 hM, ae_of_all P fun _ => rfl⟩
  intro s
  exact (originRadialPath_eval_ae hcont).mono fun ω hω => hω s

end DOZZ.Proofs
