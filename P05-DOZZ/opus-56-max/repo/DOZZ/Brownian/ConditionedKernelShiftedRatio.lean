module

public import DOZZ.Brownian.ReflectionExponentBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DOZZ.Brownian.Barrier.KilledEndpoint
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace DOZZ.Proofs

/-- The real half-normal lifetime survival function on positive horizons. -/
def brownianFirstHitSurvival (β t : ℝ) : ℝ :=
  Real.sqrt (2/Real.pi)*∫ x in (0 : ℝ)..(β/Real.sqrt t), Real.exp (-x^2/2)

/-- The scalar first-hit density, with its literal zero value off the positive time axis. -/
def brownianFirstHitDensity (a β t : ℝ) : ℝ :=
  if 0 < t then β/t*(Real.sqrt (2*Real.pi*t))⁻¹*
    Real.exp (-β^2/(2*t)+a*β-a^2*t/2) else 0

variable {ν : ℝ} {P : Measure BrownianPath} {a b c x t : ℝ} (β : ℝ) {d y : ℝ} (ha : 0 < a)
  (hb : 0 < b) (hν : 0 < ν) (hβ : 0 < β) (ht : 0 < t) (hc : 0 < c) (hx : 0 < x) (hd : 0 ≤ d)
  (hy : 0 < y)

/-- The first-hit density is measurable on the whole real time axis. -/
theorem measurable_brownianFirstHitDensity : Measurable (brownianFirstHitDensity a β) := by
  classical
  apply Measurable.ite (by measurability) _ measurable_const
  fun_prop

/-- The first-hit density is nonnegative at every time for a nonnegative level. -/
theorem brownianFirstHitDensity_nonneg (hβ : 0 ≤ β) : 0 ≤ brownianFirstHitDensity a β t := by
  classical
  by_cases ht : 0 < t
  · simp only [brownianFirstHitDensity,ite_eq_left ht]
    positivity
  simp [brownianFirstHitDensity, ite_eq_right ht]

/-- The source's Gaussian stopped likelihood multiplies the zero-drift density into the drifted density. -/
theorem brownianFirstHitDensity_tilt :
    brownianFirstHitDensity a β t = brownianFirstHitDensity 0 β t*Real.exp (a*β-a^2*t/2) := by
  classical
  by_cases ht : 0 < t
  · simp only [brownianFirstHitDensity,ite_eq_left ht,zero_mul,zero_pow (by norm_num : 2 ≠ 0),zero_div,add_zero,sub_zero,
      show -β^2/(2*t)+a*β-a^2*t/2 = -β^2/(2*t)+(a*β-a^2*t/2) by ring_nf,Real.exp_add,mul_assoc]
  simp [brownianFirstHitDensity, ite_eq_right ht]

include ht

/-- The first-hit density is continuous at every positive horizon. -/
theorem continuousAt_brownianFirstHitDensity :
    ContinuousAt (brownianFirstHitDensity a β) t := (show ContinuousAt (fun u  => β/u*(Real.sqrt (2*Real.pi*u))⁻¹*
                                                  Real.exp (-β^2/(2*u)+a*β-a^2*u/2)) t by fun_prop (disch := positivity)).congr_of_eventuallyEq (by
                                                  filter_upwards [Ioi_mem_nhds ht] with u hu
                                                  simp_all [brownianFirstHitDensity])

include hβ

/-- The actual zero-drift lifetime measure has the scalar survival function as its positive real tail. -/
theorem brownianPath_zeroDrift_firstHit_real_tail (hB : IsBrownianReal (fun t p => p t) P) :
    (P.map (fun p => (firstPassageTime p β : ℝ))).real (Ioi t) = brownianFirstHitSurvival β t := by
  let T  := NNReal.mk t ht.le
  have hm : Measurable  fun p : BrownianPath => (firstPassageTime .. : ℝ)  :=
    NNReal.continuous_coe.measurable.comp (measurable_firstPassageTime β)
  rw [Measure.real,Measure.map_apply hm measurableSet_Ioi, show (fun p : BrownianPath => (firstPassageTime p β : ℝ)) ⁻¹' Ioi t =
      {p  | T < firstPassageTime p β} by rfl,show P _ = ENNReal.ofReal _ by
      have hT : T ≠ 0 := (by
intro he
have ht0 : t = 0 := congrArg (fun u : ℝ≥0 => (u : ℝ)) he
grind)
      rw [show P _ = gaussianReal 0 T _ by
          rw [show P _ = P {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} by
              have hn : ∀ᵐ p ∂P,  ⨆ u : Iic T, p u  ≠ β := by
                rw [ae_iff]
                simpa using brownianPath_runningMaximum_atom_zero T hβ hT hB
              apply measure_congr
              filter_upwards [brownianPath_zeroDrift_hits_ae hB hβ,hn] with p hp hn
              apply propext
              rw [← not_le,firstPassageTime_le_iff, propext (iff_false_intro (not_not_intro hp)),false_or]
              constructor
              · grind
              · intro h hh
                obtain ⟨u,hu,hβu⟩ := hh
                have hm  := (brownianPath_barrier_iff_runningMaximum ..).mp h
                have hl := hβu.trans (le_ciSup (brownianPath_Iic_bddAbove ..) ⟨u,hu⟩)
                grind,
            brownianPath_barrier_probability_interval T hβ hT hB]
          exact (hB.hasLaw_eval T).measure_eq measurableSet_Icc]
      exact gaussianReal_barrier_integral T hT hβ.le]
  change (ENNReal.ofReal (_*∫ x in Icc _ (β/Real.sqrt t), _)).toReal = _
  rw [ENNReal.toReal_ofReal (by positivity)]
  unfold brownianFirstHitSurvival
  rw [intervalIntegral.integral_of_le (by positivity),integral_Icc_eq_integral_Ioc]

omit ht hβ

/-- Measures supported on positive times are identified by their masses on positive compact intervals. -/
theorem brownian_measure_eq_of_positive_Ioc (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    (hμ0 : μ (Iic 0) = 0) (hν0 : ν (Iic 0) = 0)
    (hI : ∀ s t , 0 < s → s < t → μ (Ioc s t) = ν (Ioc s t)) : μ = ν := by
  have hδ (δ : ℝ) (hδ : 0 < δ) : μ.restrict (Ioi δ) = ν.restrict (Ioi δ) := by
    apply Measure.ext_of_Ioc'
      _ _ fun _ _ _ => measure_ne_top _ _
    intro a b hab
    rw [Measure.restrict_apply measurableSet_Ioc,Measure.restrict_apply measurableSet_Ioc]
    by_cases hb : δ < b
    · simp_all
    simp_all
  have hn : ν.restrict (Ioi 0) = ν := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]
    have he : {a : ℝ | a ∉ Ioi 0} = Iic 0 := by grind
    grind)
  rw [← (Measure.restrict_eq_self_of_ae_mem (by
rw [ae_iff]
have he : {a : ℝ | a ∉ Ioi 0} = Iic 0 := by grind
grind) : μ.restrict (Ioi 0) = μ),← hn]
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS,Measure.restrict_apply hS]
  have hmono : Monotone (fun n : ℕ => S ∩ Ioi (1/((n : ℝ)+1))) := by
    intro n m hnm
    exact inter_subset_inter_right S (Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity) (by gcongr)))
  rw [← show (⋃ n : ℕ, S ∩ Ioi _) = S ∩ Ioi 0 by
      ext t
      simp only [mem_iUnion,mem_inter_iff,mem_Ioi]
      constructor
      · rintro ⟨n,ht,hε⟩
        exact ⟨ht,(by positivity : 0 < 1/((n : ℝ)+1)).trans hε⟩
      · rintro ⟨ht,hpos⟩
        obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hpos)).exists
        grind,hmono.measure_iUnion,hmono.measure_iUnion]
  congr 1
  funext n
  have he := congrArg (fun π  => π S) (hδ (1/(n+1)) (by positivity))
  simp_all

include hβ ha

/-- Every nonnegative positive-drift first-hit lifetime test integrates against the literal hitting density. -/
theorem brownianPath_positiveDrift_firstHit_density_lintegral (hB : IsBrownianReal (fun t p => p t) P) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (firstPassageTime (driftedBrownianPath a p) β) ∂P) =
      ∫⁻ t, ENNReal.ofReal (brownianFirstHitDensity a β t)*F t := by
  have hm : Measurable  fun p : BrownianPath => (firstPassageTime (driftedBrownianPath a p) β : ℝ)  :=
    NNReal.continuous_coe.measurable.comp ((measurable_firstPassageTime β).comp
      (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)))
  exact ((lintegral_map hF hm).symm.trans (by rw [show P.map (fun p => (firstPassageTime (driftedBrownianPath a p) β : ℝ)) = volume.withDensity (fun t => ENNReal.ofReal (brownianFirstHitDensity a β t)) by
                                                  let σ := fun p : BrownianPath => firstPassageTime (driftedBrownianPath a p) β
                                                  let τ := fun p : BrownianPath => firstPassageTime p β
                                                  let w (t : ℝ) := ENNReal.ofReal (Real.exp (a*β-a^2*t/2))
                                                  have hmσ : Measurable σ := (measurable_firstPassageTime β).comp
                                                    (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
                                                  rw [← show (P.map σ).map _ = P.map _ by
                                                      rw [Measure.map_map NNReal.continuous_coe.measurable hmσ]
                                                      rfl,show P.map (fun p => firstPassageTime (driftedBrownianPath a p) β) = (P.map fun p => firstPassageTime p β).withDensity (fun t => brownianGaussianLikelihood a t β) by
                                                      classical
                                                      let σ := fun p : BrownianPath => firstPassageTime (driftedBrownianPath a p) β
                                                      let τ := fun p : BrownianPath => firstPassageTime p β
                                                      have hmσ : Measurable σ := (measurable_firstPassageTime β).comp
                                                        (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
                                                      apply Measure.ext
                                                      intro S hS
                                                      have he T : P.map σ (S ∩ Iio T) =
                                                          ((P.map τ).withDensity fun t => brownianGaussianLikelihood a t β) (S ∩ Iio T) := by
                                                        let F : ℝ≥0 → ℝ≥0∞ := S.indicator (fun _ => 1)
                                                        have hF : Measurable F := measurable_const.indicator hS
                                                        have h1 : Measurable ((Iio T).indicator F) := hF.indicator measurableSet_Iio
                                                        have h2 : Measurable ((Iio T).indicator fun t => _*brownianGaussianLikelihood a t β) :=
                                                          (hF.mul (by
                                                            unfold brownianGaussianLikelihood
                                                            fun_prop)).indicator measurableSet_Iio
                                                        have ht : (∫⁻ p, (Iio T).indicator F (firstPassageTime (driftedBrownianPath a p) β) ∂P) = ∫⁻ p, (Iio T).indicator (fun t => F t*brownianGaussianLikelihood a t β) (firstPassageTime p β) ∂P := by
                                                            classical
                                                            have hmτ := measurable_finite_brownian_stoppingTime (cappedBrownianFirstPassage_isStoppingTime β T)
                                                            have hmD : Measurable (fun p => cappedBrownianFirstPassage β T (driftedBrownianPath a p)) := hmτ.comp
                                                              (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
                                                            have he : (∫⁻ p in {p | cappedBrownianFirstPassage β T (driftedBrownianPath a p) < T}, F (cappedBrownianFirstPassage β T (driftedBrownianPath a p)) ∂P) = ∫⁻ p in {p | cappedBrownianFirstPassage β T p < T}, F (cappedBrownianFirstPassage β T p)*brownianGaussianLikelihood a (cappedBrownianFirstPassage β T p) β ∂P := by
                                                                classical
                                                                let τ := cappedBrownianFirstPassage β T
                                                                have hmτ := measurable_finite_brownian_stoppingTime (τ := τ) (cappedBrownianFirstPassage_isStoppingTime β T)
                                                                let H  := {p | τ p < T}
                                                                have hH : MeasurableSet H := measurableSet_lt hmτ measurable_const
                                                                let G  := H.indicator fun p => F (τ p)
                                                                have he := brownianFiniteTilt_stoppedPath_lintegral_all (P := P) (F := G) a T hB.toIsPreBrownianReal (by fun_prop)
                                                                have hmD : Measurable  fun p => τ (driftedBrownianPath a p)  := hmτ.comp
                                                                  (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
                                                                rw [show (fun p => G _) =
                                                                    ((fun p => τ (driftedBrownianPath a p)) ⁻¹' Iio T).indicator  fun p => F (τ (driftedBrownianPath a p))  by
                                                                    grind [Set.indicator_apply, cappedBrownianFirstPassage_stop],show (fun p => brownianGaussianLikelihood ..*G _) =
                                                                    H.indicator  fun p => F (τ p)*brownianGaussianLikelihood ..  by
                                                                    funext p
                                                                    by_cases hp : τ p < T
                                                                    · simp only [G,H,Set.indicator_apply,mem_ofPred_eq,cappedBrownianFirstPassage_stop,τ,ite_eq_left hp]
                                                                      ring
                                                                    simp [G, H, Set.indicator_apply, cappedBrownianFirstPassage_stop, τ, ite_eq_right hp],lintegral_indicator (measurableSet_Iio.preimage hmD),lintegral_indicator hH] at he
                                                                exact he.trans (by
                                                                    classical
                                                                    let τ := cappedBrownianFirstPassage β T
                                                                    have hτ := cappedBrownianFirstPassage_isStoppingTime β T
                                                                    let H  := {p | τ p < T}
                                                                    have hH : MeasurableSet H := measurableSet_lt (by fun_prop) measurable_const
                                                                    let F'  := (Iio T).indicator fun t => F t*brownianGaussianLikelihood a t β
                                                                    rw [← lintegral_indicator hH,← lintegral_indicator hH]
                                                                    exact (lintegral_congr_ae (by
                                                                        filter_upwards [hB.eval_zero_ae_eq_zero] with p hp
                                                                        by_cases hh : τ p < T
                                                                        · simp only [H,F',Set.indicator_apply,mem_ofPred_eq,mem_Iio,ite_eq_left hh]
                                                                          rw [show brownianGaussianLikelihood a T _ = brownianGaussianLikelihood a _ β* brownianGaussianLikelihood a _ _ by
                                                                              let τ := cappedBrownianFirstPassage β T p
                                                                              have hτT := cappedBrownianFirstPassage_le β T p
                                                                              rw [← show β+brownianShiftPath τ p _ = p T by
                                                                                  change β+(p _-p τ) = p T
                                                                                  rw [add_tsub_cancel_of_le hτT,cappedBrownianFirstPassage_value p β T (by linarith) hh]
                                                                                  ring_nf,← brownianGaussianLikelihood_add,
                                                                                add_tsub_cancel_of_le hτT],mul_assoc]
                                                                        simp [H, F', Set.indicator_apply, ite_eq_right hh])).trans ((show (∫⁻ p, F' (τ p)*brownianGaussianLikelihood a (T-τ p) (brownianShiftPath (τ p) p (T-τ p)) ∂P) = ∫⁻ p, F' (τ p) ∂P by
                                                                        have hF : Measurable F' := ((hF.mul (by
                                                                                                                                                     unfold brownianGaussianLikelihood
                                                                                                                                                     fun_prop)).indicator measurableSet_Iio)
                                                                        let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
                                                                        have hmτ := measurable_finite_brownian_stoppingTime (τ := τ) hτ
                                                                        let G (z : ℝ≥0 × BrownianPath) := F' z.1*brownianGaussianLikelihood a (T-z.1) (z.2 (T-z.1))
                                                                        have hG : Measurable G := (hF.comp measurable_fst).mul (measurable_brownian_remainingLikelihood ..)
                                                                        have hj := brownianPath_bounded_restart_joint_map (P := P) (τ := τ) (X := τ) T hB hτ (cappedBrownianFirstPassage_le β T) (measurable_finite_stoppingTime_stopped (τ := τ) hτ)
                                                                        calc
                                                                          _ = ∫⁻ z, G z ∂(P.map τ).prod P := (lintegral_map hG (hmτ.prodMk (continuous_brownianShiftPath.measurable.comp (hmτ.prodMk measurable_id)))).symm.trans (by grind)
                                                                          _ = _ := (lintegral_prod G hG.aemeasurable).trans (by
                                                                                apply lintegral_congr
                                                                                intro t
                                                                                rw [lintegral_const_mul (F' t)
                                                                                  (show Measurable  fun p : BrownianPath => brownianGaussianLikelihood a (T-t) (p (T-t))  from
                                                                                    (measurable_brownianGaussianLikelihood a _).comp (ContinuousMap.measurable_eval _)),
                                                                                  brownian_lintegral_gaussianLikelihood_one (P := P) a _ hB.toIsPreBrownianReal,mul_one])
                                                                          _ = _ := lintegral_map hF hmτ).trans (by rfl)))
                                                            have hr : (fun p => (Iio T).indicator (fun t => F t*brownianGaussianLikelihood a t β) (firstPassageTime p β)) =ᵐ[P]
                                                                (fun p => (Iio T).indicator (fun t => F t*brownianGaussianLikelihood a t β) (cappedBrownianFirstPassage β T p)) := by
                                                              filter_upwards [brownianPath_zeroDrift_hits_ae (P := P) (β := β) hB hβ] with p hp
                                                              apply firstPassageTime_capped_indicator <;> assumption
                                                            rw [lintegral_congr_ae (by
                                                                filter_upwards [brownianPath_positiveDrift_hits_ae (P := P) (ν := a) β ha hB] with p hp
                                                                exact firstPassageTime_capped_indicator (β := β) (F := F) T hp),lintegral_congr_ae hr, show (fun p => (Iio T).indicator F _) =
                                                                {p  | cappedBrownianFirstPassage β T _ < T}.indicator
                                                                  _ by rfl,show (fun p => (Iio T).indicator _ _) =
                                                                {p  | cappedBrownianFirstPassage β T p < T}.indicator
                                                                  (fun p => F (cappedBrownianFirstPassage β T p)*brownianGaussianLikelihood a (cappedBrownianFirstPassage β T p) β) by rfl,lintegral_indicator (by measurability),
                                                              lintegral_indicator (measurableSet_lt hmτ measurable_const)]
                                                            assumption
                                                        have hleft : (Iio T).indicator F = (S ∩ Iio T).indicator (fun _ => 1) := by
                                                          funext t
                                                          by_cases hst : t ∈ S <;> by_cases htt : t < T <;>
                                                            simp only [F,Set.indicator_apply,mem_Iio,mem_inter_iff,hst,htt,ite_true,ite_false,and_true,and_false]
                                                        have hright : (Iio T).indicator (fun t => F t*brownianGaussianLikelihood a t β) =
                                                            (S ∩ Iio T).indicator (fun t => brownianGaussianLikelihood a t β) := by
                                                          funext t
                                                          by_cases hst : t ∈ S <;> by_cases htt : t < T <;>
                                                            simp only [F,Set.indicator_apply,mem_Iio,mem_inter_iff,hst,htt,ite_true,ite_false,
                                                              and_true,and_false,one_mul,zero_mul]
                                                        have ht' : (∫⁻ t, (Iio T).indicator F t ∂P.map σ) =
                                                            ∫⁻ t, (Iio T).indicator (fun t => F t*brownianGaussianLikelihood a t β) t ∂P.map τ := by
                                                          rw [lintegral_map h1 hmσ,lintegral_map h2 (measurable_firstPassageTime β : Measurable τ)]
                                                          assumption
                                                        simp_all
                                                      have hmono : Monotone (fun n : ℕ => S ∩ Iio ((n : ℝ≥0)+1)) := by
                                                        intro n m hnm
                                                        have hnm' : (n : ℝ≥0)+1 ≤ (m : ℝ≥0)+1 := by gcongr
                                                        grind
                                                      rw [← show (⋃ n , S ∩ Iio _) = S by
                                                          ext t
                                                          simp only [mem_iUnion,mem_inter_iff,mem_Iio]
                                                          constructor
                                                          · grind
                                                          · intro ht
                                                            obtain ⟨n,hn⟩ := exists_nat_gt (t : ℝ)
                                                            exact ⟨n,ht,(show t < (n : ℝ≥0) by assumption).trans (lt_add_one _)⟩,hmono.measure_iUnion,hmono.measure_iUnion]
                                                      grind, show (fun t : ℝ≥0 => brownianGaussianLikelihood a t β) = fun t : ℝ≥0 => w _ by rfl,brownian_map_withDensity_comp (w := w) _ NNReal.continuous_coe.measurable (by fun_prop),show (P.map τ).map _ = P.map  fun p => (τ p : ℝ)  by
                                                      rw [Measure.map_map NNReal.continuous_coe.measurable (measurable_firstPassageTime β)]
                                                      rfl,
                                                    show P.map (fun p => (firstPassageTime p β : ℝ)) = volume.withDensity (fun t => ENNReal.ofReal (brownianFirstHitDensity 0 β t)) by
                                                      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
                                                      have hm : Measurable  fun p : BrownianPath => (firstPassageTime .. : ℝ)  :=
                                                        NNReal.continuous_coe.measurable.comp (measurable_firstPassageTime β)
                                                      apply brownian_measure_eq_of_positive_Ioc
                                                      · rw [Measure.map_apply hm measurableSet_Iic]
                                                        apply measure_eq_zero_iff_ae_notMem.mpr
                                                        filter_upwards [(show ∀ᵐ p ∂P, 0 < firstPassageTime p β ∧ p (firstPassageTime p β) = β by
                                                            filter_upwards [hB.eval_zero_ae_eq_zero,brownianPath_zeroDrift_hits_ae (P := P) (β := β) hB hβ] with p hp hh
                                                            grind [firstPassageTime_pos_of_hit, firstPassageTime_value_of_hit])] with p hp
                                                        simp_all
                                                      · rw [withDensity_apply _ measurableSet_Iic]
                                                        apply (lintegral_eq_zero_iff (measurable_brownianFirstHitDensity (a := 0) β).ennreal_ofReal).mpr
                                                        filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
                                                        simp [brownianFirstHitDensity, ite_eq_right (not_lt.mpr ht)]
                                                      · intro s t hs hst
                                                        show P.map _ _ = volume.withDensity _ _
                                                        let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
                                                        let μ := P.map fun p => (firstPassageTime p β : ℝ)
                                                        have NNReal.continuous_coe.measurable : ContinuousOn _ (Icc s t) := fun u hu => (continuousAt_brownianFirstHitDensity (a := 0) (t := u) β (hs.trans_le hu.1)).continuousWithinAt
                                                        calc
                                                          _ = ENNReal.ofReal (μ.real (Ioc s t)) := (ENNReal.ofReal_toReal (by simp)).symm
                                                          _ = ENNReal.ofReal (∫ u in Ioc s t, brownianFirstHitDensity 0 β u) := by
                                                            rw [show μ.real (Ioc s t) = brownianFirstHitSurvival β s-brownianFirstHitSurvival β t by
                                                                rw [← Ioi_sdiff_Ioi,measureReal_sdiff (Ioi_subset_Ioi hst.le) measurableSet_Ioi (by simp),
                                                                  brownianPath_zeroDrift_firstHit_real_tail (P := P) (t := s) β hβ hs hB,
                                                                  brownianPath_zeroDrift_firstHit_real_tail (P := P) (t := t) β hβ (hs.trans hst) hB],show (∫ u in Ioc s t, brownianFirstHitDensity 0 β u) = brownianFirstHitSurvival β s-brownianFirstHitSurvival β t by
                                                                have hst := hst.le
                                                                have NNReal.continuous_coe.measurable : ContinuousOn _ (Icc s t) := fun u hu => (continuousAt_brownianFirstHitDensity (a := 0) (t := u) β (hs.trans_le hu.1)).continuousWithinAt
                                                                have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (by
                                                                    intro u hu
                                                                    have hu' : u ∈ Icc s t := by simp_all
                                                                    simpa only [Pi.neg_def,Pi.neg_apply,neg_neg] using (show HasDerivAt (brownianFirstHitSurvival β) (-brownianFirstHitDensity ..) u by
                                                                        have ht := (hs.trans_le hu'.1)
                                                                        have hi := (((show Continuous (fun x  => Real.exp (-x^2/2)) by fun_prop).integral_hasStrictDerivAt (0 : ℝ) (β/Real.sqrt u)).hasDerivAt.comp u ((hasDerivAt_const ..).div (Real.hasDerivAt_sqrt ht.ne') (by positivity))).const_mul
                                                                          (Real.sqrt (2/Real.pi))
                                                                        simp only [Function.comp_def] at hi
                                                                        change HasDerivAt (fun u => Real.sqrt (2/Real.pi)*∫ x in _.._, Real.exp (_/2)) _ u
                                                                        convert hi using 1
                                                                        simp only [brownianFirstHitDensity,ite_eq_left ht,zero_mul,zero_pow (by norm_num : 2 ≠ 0),zero_div,add_zero,sub_zero]
                                                                        rw [show -(β/Real.sqrt u)^2/2 = -β^2/(2*u) by grind,Real.sqrt_mul (by positivity),← brownian_gaussian_normalization]
                                                                        grind).neg) (NNReal.continuous_coe.measurable.intervalIntegrable_of_Icc hst)
                                                                grind [intervalIntegral.integral_of_le]]
                                                          _ = _ := by
                                                            rw [withDensity_apply _ measurableSet_Ioc,ofReal_integral_eq_lintegral_ofReal ((NNReal.continuous_coe.measurable.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
                                                              (ae_of_all _ fun u => brownianFirstHitDensity_nonneg (a := 0) (t := u) β hβ.le)],
                                                    ← withDensity_mul volume (measurable_brownianFirstHitDensity (a := 0) β).ennreal_ofReal (by fun_prop)]
                                                  congr 1
                                                  funext t
                                                  change ENNReal.ofReal _*ENNReal.ofReal _ = _
                                                  grind [ENNReal.ofReal_mul, brownianFirstHitDensity_nonneg, brownianFirstHitDensity_tilt]])).trans (lintegral_withDensity_eq_lintegral_mul volume (measurable_brownianFirstHitDensity (a := a) β).ennreal_ofReal hF)

include ht

/-- The entrance density equals the hitting density times its Doob harmonic factor. -/
theorem conditionedPositiveEntranceDensity_eq_firstHit :
    conditionedPositiveEntranceDensity a t β = conditionedH a β*brownianFirstHitDensity a β t/a := by
  rw [conditionedPositiveEntranceDensity,ite_eq_left  ⟨ha.le,ht,hβ⟩ ,
    ite_eq_right ha.ne',show brownianFirstHitDensity .. = Real.sqrt (2/Real.pi)*t^(-(3/2 : ℝ))*β/2* Real.exp (-β^2/(2*t)+a*β-a^2*t/2) by
      rw [brownianFirstHitDensity,ite_eq_left ht, show β/t*(Real.sqrt _)⁻¹ = β*((Real.sqrt (2*Real.pi*t))⁻¹/t) by ring_nf,show (Real.sqrt _)⁻¹/t = Real.sqrt (2/Real.pi)/2*t^(-(3/2 : ℝ)) by
          rw [Real.rpow_neg ht.le,show t^(3/2 : ℝ) = t*Real.sqrt t by rw [show (3/2 : ℝ) = 1+1/2 by norm_num,Real.rpow_add ht,Real.rpow_one,← Real.sqrt_eq_rpow],Real.sqrt_mul (by positivity),← brownian_gaussian_normalization]
          ring]
      ring_nf, show -β^2/(2*t)+a*β-a^2*t/2 =  -β^2/(2*t)-a^2*t/2 +a*β by ring_nf,Real.exp_add]
  symm
  calc
    _ =  conditionedH a β*Real.exp (a*β) *Real.sqrt (2/Real.pi)*t^(-(3/2 : ℝ))*β/2*
        Real.exp (-β^2/(2*t)-a^2*t/2)/a := by ring_nf
    _ = _ := by rw [show conditionedH ..*Real.exp _ = 2*Real.sinh (a*β) by
                    rw [conditionedH,ite_eq_right ha.ne',Real.sinh_eq,sub_mul,one_mul]
                    have he : Real.exp (-2*a*β)*Real.exp (a*β) = Real.exp (-(a*β)) := by
                      rw [← Real.exp_add]
                      ring_nf
                    grind]; ring_nf

omit ht hβ ha

/-- The hitting density is jointly measurable in drift, level and time. -/
theorem measurable_brownianFirstHitDensity_joint :
    Measurable  fun z : ℝ × ℝ × ℝ => brownianFirstHitDensity z.1 z.2.1 z.2.2  := by
  classical
  apply Measurable.ite (by measurability) _ measurable_const
  fun_prop

/-- The endpoint-dependent part of the ratio between a shifted `(b,c)` kernel and an unshifted
`(a,c)` kernel. The omitted factor is positive and independent of the endpoint. -/
def conditionedKernelShiftedDensityRatio
    (a b c t d y : ℝ) : ℝ :=
  Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
    (Real.sinh (b * (y + d)) / Real.sinh (a * y)) *
      (Real.sinh (c * (y + d)) / Real.sinh (c * y))

include hν

theorem shiftedRatio_conditionedH_sinh :
    conditionedH ν x = 2 * Real.exp (-ν * x) * Real.sinh (ν * x) := by
  simp only [conditionedH, ite_eq_right (ne_of_gt hν)]
  have h := one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh (z := ν * x)
  grind

include ht hx hy

/-- For strictly positive drift, the transition density's endpoint dependence is a fixed positive
factor times its Gaussian and two hyperbolic-sine factors. -/
theorem conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor :
    conditionedPositiveTransitionDensity ν t x y =
       2 * Real.exp (-ν ^ 2 * t / 2 - x ^ 2 / (2 * t)) /
        (Real.sqrt (2 * Real.pi * t) * Real.sinh (ν * x))  *
        (Real.exp (-y ^ 2 / (2 * t)) * Real.sinh (ν * y) * Real.sinh (x * y / t)) := by
  simp [conditionedPositiveTransitionDensity, hν.le, ht, hx, hy,
    brownianHeatDensity_sub_factor ht (x := x) (y := y), shiftedRatio_conditionedH_sinh (x := y) hν, shiftedRatio_conditionedH_sinh (x := x) hν]
  field_simp
  conv_lhs => rw [← Real.exp_add, ← Real.exp_add]
  conv_rhs => rw [← Real.exp_add, ← Real.exp_add]
  grind

omit hν

include ha hd

/-- The shifted ratio proved monotone above is exactly the state-dependent part of the ratio of
the positive-drift transition densities. -/
theorem conditionedPositiveTransitionDensity_shifted_eq_ratio (hab : a ≤ b) :
    conditionedPositiveTransitionDensity b t x (y + d) =
       Real.exp (-((b ^ 2 - a ^ 2) * t / 2)) *
        (Real.sinh (a * x) / Real.sinh (b * x))  *
        conditionedKernelShiftedDensityRatio a b (x / t) t d y *
          conditionedPositiveTransitionDensity a t x y := by
  have hcy  :=
    (Real.sinh_pos_iff.mpr (mul_pos (div_pos hx ht) hy)).ne'
  have hcaY  :=
    (Real.sinh_pos_iff.mpr (mul_pos ha hy)).ne'
  have hExp : Real.exp (-(y + d) ^ 2 / (2 * t)) =
      Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
        Real.exp (-y ^ 2 / (2 * t)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor (lt_of_lt_of_le ha hab) ht hx (by linarith),
    conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor ha ht hx hy, show 2 * Real.exp _ /
          (Real.sqrt _ * Real.sinh _) =
      Real.exp (-((b ^ 2 - a ^ 2) * t / 2)) *
        (Real.sinh (a * x) / Real.sinh (b * x)) *
          (2 * Real.exp (-a ^ 2 * t / 2 - x ^ 2 / (2 * t)) /
            (Real.sqrt (2 * Real.pi * t) * Real.sinh (a * x))) by
      field_simp
      rw [← Real.exp_add]
      grind]
  dsimp [conditionedKernelShiftedDensityRatio]
  grind

omit ht hx

include hb

theorem hasDerivAt_sinhShift_ratio :
    HasDerivAt (fun z  => Real.sinh (b * (z + d)) / Real.sinh (a * z))
      ((Real.sinh (b * (y + d)) / Real.sinh (a * y)) *
        (conditionedKernelScore b (y + d) - conditionedKernelScore a y)) y := by
  have hnumArg : HasDerivAt (fun z  => b * (z + d)) b y := by
    convert ((hasDerivAt_id y).add_const d).const_mul b using 1 <;> simp
  have hdenArg : HasDerivAt (fun z  => a * z) a y := by
    convert (hasDerivAt_id y).const_mul a using 1 <;> simp
  have hnum := (Real.hasDerivAt_sinh _).comp y hnumArg
  have hden := (Real.hasDerivAt_sinh (a * y)).comp y hdenArg
  have hdenPos  := Real.sinh_pos_iff.mpr (mul_pos ha hy)
  have hquot := hnum.div hden hdenPos.ne'
  have hquot' : HasDerivAt
      (fun z  => Real.sinh (b * (z + d)) / Real.sinh (a * z))
      ((Real.cosh (b * (y + d)) * b * Real.sinh (a * y) -
          Real.sinh (b * (y + d)) * (Real.cosh (a * y) * a)) /
        Real.sinh (a * y) ^ 2) y := by
    assumption
  have halgebra :
      (Real.cosh (b * (y + d)) * b * Real.sinh (a * y) -
          Real.sinh (b * (y + d)) * (Real.cosh (a * y) * a)) /
        Real.sinh (a * y) ^ 2 =
      (Real.sinh (b * (y + d)) / Real.sinh (a * y)) *
        (conditionedKernelScore b (y + d) - conditionedKernelScore a y) := by
    dsimp [conditionedKernelScore]
    field_simp
  grind

include hc

/-- The shifted kernel likelihood ratio has logarithmic derivative equal to the sum of the
Gaussian shift and two hyperbolic score increments. -/
theorem hasDerivAt_conditionedKernelShiftedDensityRatio :
    HasDerivAt (conditionedKernelShiftedDensityRatio a b c t d)
      (conditionedKernelShiftedDensityRatio a b c t d y *
        (-(d / t) + (conditionedKernelScore b (y + d) - conditionedKernelScore a y) +
          (conditionedKernelScore c (y + d) - conditionedKernelScore c y))) y := by
  change HasDerivAt (fun z : ℝ =>
    Real.exp (_ - _ / (2 * t)) *
      _ *
        _) _ y
  convert  (((Real.hasDerivAt_exp _).comp y (by convert ((hasDerivAt_id y).const_mul (-(d / t))).sub_const (d ^ 2 / (2 * t)) using 1 <;> simp)).mul (hasDerivAt_sinhShift_ratio ha hb hd hy)).mul (hasDerivAt_sinhShift_ratio hc hc hd hy)  using 1
  · rfl
  · dsimp [conditionedKernelShiftedDensityRatio]
    ring_nf

omit ha hy hd hb hc

/-- Endpoint-dependent likelihood ratio for shifting a positive-drift transition density against
the zero-drift BES(3) kernel. The factor `sinh (b (y+d)) / y` is the continuous zero-parameter
limit of the first hyperbolic quotient in `conditionedKernelShiftedDensityRatio`. -/
def conditionedKernelShiftedZeroDensityRatio
    (b c t d y : ℝ) : ℝ :=
  Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
    (Real.sinh (b * (y + d)) / y) *
      (Real.sinh (c * (y + d)) / Real.sinh (c * y))

include ht hy

include hd hb hc in
/-- The shifted zero-drift likelihood ratio has logarithmic derivative equal to its shifted-score
difference. -/
theorem hasDerivAt_conditionedKernelShiftedZeroDensityRatio :
    HasDerivAt (conditionedKernelShiftedZeroDensityRatio b c t d)
      (conditionedKernelShiftedZeroDensityRatio b c t d y *
        (-(d / t) + (conditionedKernelScore b (y + d) - 1 / y) +
          (conditionedKernelScore c (y + d) - conditionedKernelScore c y))) y := by
  change HasDerivAt (fun z : ℝ =>
     Real.exp (_ - _ / (2 * t)) *
      _  *
        _) _ y
  convert  ((show HasDerivAt (fun z : ℝ => Real.exp (_ * z - _)) (_ * (-(d / t))) y from (Real.hasDerivAt_exp _).comp y (by
           convert ((hasDerivAt_id y).const_mul (-(d / t))).add_const (-(d ^ 2 / (2 * t))) using 1
           · rfl
           simp)).mul (show HasDerivAt (fun z : ℝ => Real.sinh (b * (z + d)) / z) ((Real.sinh (b * (y + d)) / y) * (conditionedKernelScore b (y + d) - 1 / y)) y by
      have hquot' : HasDerivAt (fun z  => Real.sinh (b * (z + d)) / z)
          ((Real.cosh (b * (y + d)) * b * y - Real.sinh (b * (y + d))) / y ^ 2) y := by
        convert  ((Real.hasDerivAt_sinh (b * (y + d))).comp y (by convert ((hasDerivAt_id y).add_const d).const_mul b using 1 <;> simp)).div (hasDerivAt_id y) hy.ne'  using 1
        · rfl
        simp
      have hden : Real.sinh (b * (y + d)) ≠ 0 :=
        (Real.sinh_pos_iff.mpr (by positivity)).ne'
      grind [conditionedKernelScore])).mul (hasDerivAt_sinhShift_ratio hc hc hd hy)  using 1
  · dsimp [conditionedKernelShiftedZeroDensityRatio]
    ring_nf

include hx

theorem conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor :
    conditionedPositiveTransitionDensity 0 t x y =
       2 * Real.exp (-x ^ 2 / (2 * t)) /
        (Real.sqrt (2 * Real.pi * t) * x)  *
        (Real.exp (-y ^ 2 / (2 * t)) * y * Real.sinh (x / t * y)) := by
  simp [conditionedPositiveTransitionDensity, conditionedH, ht, hx, hy]
  rw [brownianHeatDensity_sub_factor ht  ]
  have hexp : Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) =
      Real.exp (-x ^ 2 / (2 * t)) * Real.exp (-y ^ 2 / (2 * t)) := by
    rw [← Real.exp_add]
    ring_nf
  grind

omit hy

include hd hb

/-- The actual transition-density likelihood ratio from drift `b` with endpoint shift `b*t`,
compared to the unshifted zero-drift kernel, is antitone. This closes the zero-parameter endpoint
of the drift quantile comparison. -/
theorem conditionedPositiveTransitionDensity_shifted_zero_ratio_antitoneOn (hdt : d / t = b) :
    AntitoneOn
      (fun y => conditionedPositiveTransitionDensity b t x (y + d) /
        conditionedPositiveTransitionDensity 0 t x y) (Set.Ioi 0) := by
  have hR : AntitoneOn (conditionedKernelShiftedZeroDensityRatio b (x / t) t d) (Set.Ioi 0) := by
      have hc := (div_pos hx ht)
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (by
          change ContinuousOn (fun y : ℝ =>
            Real.exp (_ - _ / (2 * t)) *
              _ *
                _) (Set.Ioi 0)
          have hG : ContinuousOn (fun y : ℝ => Real.sinh (b * (y + d)) / y) (Set.Ioi 0) := by
            apply (Real.continuous_sinh.comp
              (by fun_prop)).continuousOn.div
              continuousOn_id
            grind
          have hH : ContinuousOn (fun y : ℝ =>
              Real.sinh ((x / t) * (y + d)) / Real.sinh ((x / t) * y)) (Set.Ioi 0) := by
            apply (Real.continuous_sinh.comp
              (by fun_prop)).continuousOn.div
              (by fun_prop)
            intro y hy
            exact (Real.sinh_pos_iff.mpr (mul_pos hc (by assumption))).ne'
          fun_prop) ?_ ?_
      · intro y hy
        exact (hasDerivAt_conditionedKernelShiftedZeroDensityRatio hb ht hc hd (by simpa using hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy' : 0 < y := by simpa using hy
        rw [(hasDerivAt_conditionedKernelShiftedZeroDensityRatio hb ht hc hd hy').deriv]
        have hyD : 0 < y + d := by linarith
        have hscoreStateB : conditionedKernelScore b (y + d) ≤ conditionedKernelScore b y := by
          have hanti := (conditionedKernelScore_strictAntiOn_state hb).antitoneOn
          bound
        have hscoreB := conditionedKernelScore_zero_increment_bounds hb hy'
        have hscoreStateC : conditionedKernelScore (x / t) (y + d) ≤ conditionedKernelScore (x / t) y := by
          have hanti := (conditionedKernelScore_strictAntiOn_state hc).antitoneOn
          bound
        have hratio : 0 < conditionedKernelShiftedZeroDensityRatio b (x / t) t d y := by
          dsimp [conditionedKernelShiftedZeroDensityRatio]
          positivity
        nlinarith
  have hC : 0 < Real.exp (-b ^ 2 * t / 2) * (x / Real.sinh (b * x)) := by
    positivity
  have hden y (hy : 0 < y) :
      0 < conditionedPositiveTransitionDensity 0 t x y := by
    rw [conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx hy]
    positivity
  have hfactor y (hy : 0 < y) :
      conditionedPositiveTransitionDensity b t x (y + d) /
        conditionedPositiveTransitionDensity 0 t x y =
       Real.exp (-b ^ 2 * t / 2) * (x / Real.sinh (b * x))  *
        conditionedKernelShiftedZeroDensityRatio b (x / t) t d y := by
    rw [show conditionedPositiveTransitionDensity b t x _ = (Real.exp (-b ^ 2 * t / 2) * (x / Real.sinh (b * x))) * conditionedKernelShiftedZeroDensityRatio b (x / t) t d y * conditionedPositiveTransitionDensity 0 t x y by
        have hyD : 0 < y + d := by linarith
        let Cb := 2 * Real.exp (-b ^ 2 * t / 2 - x ^ 2 / (2 * t)) /
            (Real.sqrt (2 * Real.pi * t) * Real.sinh (b * x))
        let C0 := 2 * Real.exp (-x ^ 2 / (2 * t)) /
            (Real.sqrt (2 * Real.pi * t) * x)
        let K := Real.exp (-b ^ 2 * t / 2) * (x / Real.sinh (b * x))
        have hC : Cb = K * C0 := by
          dsimp [Cb, C0, K]
          field_simp
          rw [← Real.exp_add]
          grind
        rw [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor
      hb ht hx hyD, conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx hy, show Real.exp (-(y + d) ^ 2 / (2 * t)) =
            Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
              Real.exp (-y ^ 2 / (2 * t)) by
            rw [← Real.exp_add]
            ring_nf, show 2 * Real.exp _ /
                (Real.sqrt _ * Real.sinh _) =
               Real.exp _ * (x / Real.sinh _)  *
                (2 * Real.exp _ /
                  (Real.sqrt _ * x)) by assumption]
        dsimp [conditionedKernelShiftedZeroDensityRatio]
        field_simp]
    field_simp [(hden y hy).ne']
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  aesop

end DOZZ.Proofs
