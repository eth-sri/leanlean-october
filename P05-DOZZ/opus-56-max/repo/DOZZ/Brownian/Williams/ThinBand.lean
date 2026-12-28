module

public import DOZZ.Brownian.Williams.MaximumGeometry
public import DOZZ.Brownian.ConditionedKernelShiftedRatio
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.Barrier.KilledEndpoint
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.FourPoint.FourPointT

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace DOZZ.Proofs

variable (P : Measure BrownianPath) (a : ℝ) {τ : BrownianPath → ℝ≥0} (ν c ε m : ℝ) (hm : 0 < m)
  (hν : 0 < ν) (T : ℝ≥0) (p : BrownianPath) {F : StoppedBrownianPath → ℝ≥0∞} (hε : 0 < ε)
  (hF : Measurable F) {G : BrownianPath → ℝ≥0∞} (hG : Measurable G)

/-- A raw stopped lifetime and its entire stopped path are jointly measurable. -/
theorem measurable_brownianStoppedMark_stopped (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t)) (fun p => (τ p))) :
    Measurable[hτ.measurableSpace] (fun p => (τ p,stopBrownianPath p (τ p))) :=
  (measurable_finite_stoppingTime_stopped hτ).prodMk (by
      have ha : StronglyAdapted (brownianRawFiltration (fun t (p : BrownianPath) => p t)
          ContinuousMap.measurable_eval) _ :=
        fun t => (measurable_stopBrownianPath_raw t).stronglyMeasurable
      have hc p : Continuous (stopBrownianPath p) :=
        continuous_stopBrownianPath.comp (continuous_id.prodMk continuous_const)
      exact measurable_stoppedValue (ha.isStronglyProgressive_of_continuous hc) hτ)

/-- Drifted capped first passage is a stopping time of the original raw Brownian history. -/
theorem cappedBrownianFirstPassage_drift_isStoppingTime :
    IsStoppingTime (brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t))
      (fun p => (cappedBrownianFirstPassage c T (driftedBrownianPath a p))) := by
  intro s
  have hm : Measurable[brownianRawFiltration (fun t (p : BrownianPath) => p t)
      (ContinuousMap.measurable_eval) s]
      (fun p => driftedBrownianPath a (stopBrownianPath ..)) :=
    continuous_driftedBrownianPath.measurable.comp
      (measurable_const.prodMk (measurable_stopBrownianPath_raw s))
  have hcross : MeasurableSet[brownianRawFiltration (fun t p => p t)
      (ContinuousMap.measurable_eval) s]
      {p  | ∃ u ≤ s, c ≤ driftedBrownianPath a p u} := by
    have hglobal  :=
      ((brownianRawFiltration ..).le s) _ (measurableSet_brownianPath_crossing c s)
    have hh := hglobal.preimage hm
    convert hh using 1
    ext p
    constructor
    · rintro ⟨u,hu,hcu⟩
      refine ⟨u,hu,?_⟩
      change c ≤ p _+a*(u : ℝ)
      rw [min_eq_left hu]
      assumption
    · rintro ⟨u,hu,hcu⟩
      refine ⟨u,hu,?_⟩
      change c ≤ p _+a*(u : ℝ) at hcu
      rwa [min_eq_left hu] at hcu
  have he : {p  | (cappedBrownianFirstPassage c T (driftedBrownianPath a p) : WithTop ℝ≥0) ≤ s} =
      if T ≤ s then univ else {p | ∃ u ≤ s, c ≤ driftedBrownianPath a p u} := by
    grind [WithTop.coe_le_coe, cappedBrownianFirstPassage_le_iff]
  measurability

/-- Adding drift to a stopped mark clips that drift at the literal marked lifetime. -/
def brownianDriftStoppedMark (a : ℝ) (u : StoppedBrownianPath) : StoppedBrownianPath :=
  (u.1,stopBrownianPath (driftedBrownianPath a u.2) u.1)

/-- Drift addition on lifetime-marked stopped paths is continuous. -/
theorem continuous_brownianDriftStoppedMark : Continuous (brownianDriftStoppedMark a) :=
  continuous_fst.prodMk (continuous_stopBrownianPath.comp (continuous_fst.prodMk
    (continuous_driftedBrownianPath.comp (continuous_const.prodMk continuous_snd))))

/-- Stopping before the marked time commutes with adding a clipped drift. -/
theorem brownianDriftStoppedMark_stop (τ : ℝ≥0) :
    brownianDriftStoppedMark a (τ,stopBrownianPath p τ) = (τ,stopBrownianPath (driftedBrownianPath a p) τ) := by
  unfold brownianDriftStoppedMark
  apply Prod.ext
  · rfl
  dsimp
  apply ContinuousMap.ext
  intro t
  change p _+a*((min .. : ℝ≥0) : ℝ) = p _+a*((min .. : ℝ≥0) : ℝ)
  simp

/-- The lifetime-marked drifted prefix is measurable in its genuine stopping history. -/
theorem measurable_brownianDriftStoppedMark_stopped (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t)) (fun p => (τ p))) :
    Measurable[hτ.measurableSpace] (fun p => (τ p,stopBrownianPath (driftedBrownianPath a p) (τ p))) := by
  convert (continuous_brownianDriftStoppedMark a).measurable.comp
    (measurable_brownianStoppedMark_stopped hτ) using 1
  funext p
  exact (brownianDriftStoppedMark_stop ..).symm

/-- Capping the Brownian input at the terminal time preserves drifted capped first passage. -/
theorem cappedBrownianFirstPassage_drift_stop :
    cappedBrownianFirstPassage c T (driftedBrownianPath a (stopBrownianPath p T)) =
      cappedBrownianFirstPassage c T (driftedBrownianPath a p) := by
  unfold cappedBrownianFirstPassage
  congr 1
  congr 1
  ext u
  change  u ≤ T ∧ c ≤ p _+a*(u : ℝ)  ↔  _ ∧ c ≤ _+_ 
  grind

/-- Stopping a drifted prefix no later than the cap ignores all later changes to the Brownian input. -/
theorem stopBrownianPath_drift_stop {τ : ℝ≥0} (hτ : τ ≤ T) :
    stopBrownianPath (driftedBrownianPath a (stopBrownianPath p T)) τ =
      stopBrownianPath (driftedBrownianPath a p) τ := by
  apply ContinuousMap.ext
  intro t
  change p _+a*((min .. : ℝ≥0) : ℝ) = p _+a*((min .. : ℝ≥0) : ℝ)
  grind

/-- Successive literal drift translations add their parameters. -/
theorem driftedBrownianPath_add (b : ℝ) :
    driftedBrownianPath a (driftedBrownianPath b p) = driftedBrownianPath (a+b) p := by
  apply ContinuousMap.ext
  intro t
  change  _+_ +_ = _+_*(t : ℝ)
  ring

include hF hG

/-- Restart factors every marked stopped prefix and every full drifted future test. -/
theorem brownianPath_bounded_restart_marked_lintegral (hB : IsBrownianReal (fun t p => p t) P) (hτ : IsStoppingTime (brownianRawFiltration (fun t p => p t)
      (fun t => ContinuousMap.measurable_eval t)) (fun p => (τ p))) (hτT : ∀ p, τ p ≤ T) :
    (∫⁻ p, F (τ p,stopBrownianPath (driftedBrownianPath a p) (τ p))*
      G (driftedBrownianPath a (brownianShiftPath (τ p) p)) ∂P) =
      (∫⁻ p, F (τ p,stopBrownianPath (driftedBrownianPath a p) (τ p)) ∂P)*
        ∫⁻ q, G (driftedBrownianPath a q) ∂P := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X (p : BrownianPath) := (τ p,stopBrownianPath (driftedBrownianPath a p) (τ p))
  have hX := measurable_brownianDriftStoppedMark_stopped a hτ
  have hmX : Measurable X := hX.mono hτ.measurableSpace_le le_rfl
  have hmD : Measurable (driftedBrownianPath a) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  let J (z : StoppedBrownianPath × BrownianPath) := F z.1*G (driftedBrownianPath a z.2)
  calc
    _ = ∫⁻ z, J z ∂P.map  fun p => (X p,brownianShiftPath (τ p) p)  :=
      (lintegral_map (by fun_prop) (hmX.prodMk (continuous_brownianShiftPath.measurable.comp ((measurable_finite_brownian_stoppingTime hτ).prodMk measurable_id)))).symm
    _ = (∫⁻ u, F u ∂P.map X)*∫⁻ q, G (driftedBrownianPath a q) ∂P := Eq.trans (by rw [brownianPath_bounded_restart_joint_map T hB hτ hτT hX]) (lintegral_prod_mul  hF.aemeasurable  (hG.comp hmD).aemeasurable)
    _ = _ := by rw [lintegral_map hF hmX]

include hm

/-- Finite first-hit band tests factor at the genuine negative-drift stopping time. -/
theorem brownianPath_oppositeDrift_firstHit_marked_future_lintegral (hB : IsBrownianReal (fun t p => p t) P) :
    (∫⁻ p in {p | cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p) < T},
      F (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p),
        stopBrownianPath (driftedBrownianPath (-ν) p)
          (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p)))*
      G (driftedBrownianPath (-ν) (brownianShiftPath
        (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p)) p)) ∂P) =
      ENNReal.ofReal (Real.exp (-2*ν*m))*
        (∫⁻ p in {p | cappedBrownianFirstPassage m T (driftedBrownianPath ν p) < T},
          F (cappedBrownianFirstPassage m T (driftedBrownianPath ν p),
            stopBrownianPath (driftedBrownianPath ν p)
              (cappedBrownianFirstPassage m T (driftedBrownianPath ν p))) ∂P)*
        ∫⁻ q, G (driftedBrownianPath (-ν) q) ∂P := by
  classical
  let τ (p : BrownianPath) := cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p)
  have hτ := cappedBrownianFirstPassage_drift_isStoppingTime (-ν) m T
  let H  := {p | τ p < T}
  have hH : MeasurableSet H := measurableSet_lt (measurable_finite_brownian_stoppingTime (τ := τ) hτ) measurable_const
  let F' : StoppedBrownianPath → ℝ≥0∞ := (Prod.fst ⁻¹' Iio T).indicator F
  have he := brownianPath_bounded_restart_marked_lintegral (τ := τ) (F := F') (G := G) P (-ν) T (hF.indicator (measurableSet_Iio.preimage measurable_fst)) hG hB hτ  fun p => cappedBrownianFirstPassage_le .. 
  rw [show (fun p => F' _*
      G _) =
      H.indicator  fun p => F (τ p,stopBrownianPath (driftedBrownianPath (-ν) p) (τ p))*
        G (driftedBrownianPath (-ν) (brownianShiftPath (τ p) p))  by
      funext p
      simp [F', H, Set.indicator_apply],show (fun p => F' _) =
      H.indicator _ by rfl,lintegral_indicator hH,lintegral_indicator hH] at he
  exact he.trans (by rw [show  ∫⁻ p in {p | cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p) < T}, F (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p), stopBrownianPath (driftedBrownianPath (-ν) p) (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p))) ∂P  = ENNReal.ofReal (Real.exp (-2*ν*m))* ∫⁻ p in {p | cappedBrownianFirstPassage m T (driftedBrownianPath ν p) < T}, F (cappedBrownianFirstPassage m T (driftedBrownianPath ν p), stopBrownianPath (driftedBrownianPath ν p) (cappedBrownianFirstPassage m T (driftedBrownianPath ν p))) ∂P by
                         classical
                         let τ (p : BrownianPath) := cappedBrownianFirstPassage m T (driftedBrownianPath ν p)
                         have hτ := cappedBrownianFirstPassage_drift_isStoppingTime ν m T
                         let H  := {p | τ p < T}
                         have hH : MeasurableSet H := measurableSet_lt (measurable_finite_brownian_stoppingTime (τ := τ) hτ) measurable_const
                         let A (p : BrownianPath) := (τ p,stopBrownianPath (driftedBrownianPath ν p) (τ p))
                         let J  := H.indicator fun p => F (A p)
                         have hJ : Measurable J := (hF.comp ((measurable_brownianDriftStoppedMark_stopped (τ := τ) ν hτ).mono
                                    hτ.measurableSpace_le le_rfl)).indicator hH
                         have hJstop p : J (stopBrownianPath p T) = J p := by
                           grind [cappedBrownianFirstPassage_drift_stop, stopBrownianPath_drift_stop, Set.indicator_apply]
                         have htilt := brownianFiniteTilt_stoppedPath_lintegral_all (P := P) (F := J) (-2*ν) T hB.toIsPreBrownianReal hJ
                         let L  := ENNReal.ofReal (Real.exp (-2*ν*m))
                         let F' : StoppedBrownianPath → ℝ≥0∞ :=
                           (Prod.fst ⁻¹' Iio T).indicator fun u => L*F (brownianDriftStoppedMark ν u)
                         rw [show (fun p => J _) =
                             {p  | cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p) < T}.indicator
                                fun p => F (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p),
                                 stopBrownianPath (driftedBrownianPath (-ν) p)
                                   (cappedBrownianFirstPassage m T (driftedBrownianPath (-ν) p)))  by
                             funext p
                             rw [hJstop]
                             simp only [J,H,A,τ,show ∀ p : BrownianPath, driftedBrownianPath ν (driftedBrownianPath (-2*ν) p) =
                               driftedBrownianPath (-ν) p by
                                 grind [driftedBrownianPath_add],Set.indicator_apply,mem_ofPred_eq], lintegral_indicator (by measurability)] at htilt
                         calc
                           _ = _ := htilt.trans (lintegral_congr_ae (by
                        filter_upwards [hB.eval_zero_ae_eq_zero] with p hp0
                        rw [hJstop]
                        by_cases hp : τ p < T
                        · simp only [J,H,F',A,Set.indicator_apply,mem_ofPred_eq,mem_preimage,mem_Iio,
                            ite_eq_left hp,brownianDriftStoppedMark_stop]
                          rw [show brownianGaussianLikelihood .. = ENNReal.ofReal (Real.exp (-2*ν*m))* brownianGaussianLikelihood .. by
                              let τ := cappedBrownianFirstPassage m T (driftedBrownianPath ν p)
                              have hτT := cappedBrownianFirstPassage_le m T (driftedBrownianPath ν p)
                              have hv := cappedBrownianFirstPassage_value _ m T (by
                                  change p 0+ν*(0 : ℝ) < m
                                  linarith) hp
                              change p τ+ν*(τ : ℝ) = m at hv
                              calc
                                _ = brownianGaussianLikelihood ..*
                                    brownianGaussianLikelihood .. := by
                                  rw [← brownianGaussianLikelihood_add,add_tsub_cancel_of_le hτT,show p τ+brownianShiftPath τ p (T-τ) = p T by
                                      change p τ+(p (τ+(T-τ))-p τ) = p T
                                      rw [add_tsub_cancel_of_le hτT]
                                      ring]
                                _ = _ := by
                                  congr 1
                                  unfold brownianGaussianLikelihood
                                  grind]
                          ring
                        aesop))
                           _ = _ :=  show  ∫⁻ p, F' (τ p,stopBrownianPath p (τ p))*brownianGaussianLikelihood (-2*ν) (T-τ p) (brownianShiftPath (τ p) p (T-τ p)) ∂P  = ∫⁻ p, F' (τ p,stopBrownianPath p (τ p)) ∂P by
                             have hF : Measurable F' :=  (measurable_const.mul (hF.comp (continuous_brownianDriftStoppedMark ν).measurable)).indicator (measurableSet_Iio.preimage measurable_fst) 
                             let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
                             let X (p : BrownianPath) := (τ p,stopBrownianPath p (τ p))
                             have hX := measurable_brownianStoppedMark_stopped (τ := τ) hτ
                             have hmX  := hX.mono hτ.measurableSpace_le le_rfl
                             let G (z : StoppedBrownianPath × BrownianPath) := F' z.1*brownianGaussianLikelihood (-2*ν) (T-z.1.1) (z.2 (T-z.1.1))
                             have hG  :=
                               (hF.comp  measurable_fst).mul
                                 ((measurable_brownian_remainingLikelihood (-2*ν) T).comp
        
                                   (measurable_fst.fst.prodMk measurable_snd))
                             have hj := brownianPath_bounded_restart_joint_map (P := P) (τ := τ) (X := X) T hB hτ ( fun p => cappedBrownianFirstPassage_le ..  : ∀ p, τ p ≤ T) hX
                             calc
                               _ = ∫⁻ z, G z ∂P.map  fun p => (X p,brownianShiftPath (τ p) p)  :=
                                 (lintegral_map hG (hmX.prodMk (continuous_brownianShiftPath.measurable.comp ((measurable_finite_brownian_stoppingTime (τ := τ) hτ).prodMk measurable_id)))).symm
                               _ = ∫⁻ z, G z ∂(P.map X).prod P := by grind
                               _ = _ := (lintegral_prod G hG.aemeasurable).trans (by
                                     apply lintegral_congr
                                     intro u
                                     rw [lintegral_const_mul (F' u)
                                       (show Measurable  fun p : BrownianPath => brownianGaussianLikelihood _ (T-u.1) (p (T-u.1))  from
                                         (measurable_brownianGaussianLikelihood _ _).comp (ContinuousMap.measurable_eval _)),
                                       brownian_lintegral_gaussianLikelihood_one (P := P) _ _ hB.toIsPreBrownianReal,mul_one])
                               _ = _ := lintegral_map hF hmX 
                           _ = L*∫⁻ p, J p ∂P := by rw [show (fun p => F' (τ p,stopBrownianPath p (τ p))) =  fun p => L*J p  by
                                                        simp [F', J, H, A, Set.indicator_apply, brownianDriftStoppedMark_stop],lintegral_const_mul L hJ]
                           _ = _ := by
                             grind [lintegral_indicator]])

omit hF hG hm

/-- The preterminal capped-hit event excludes the no-hit value zero. -/
theorem cappedBrownianFirstPassage_lt_iff_hit :
    cappedBrownianFirstPassage m T p < T ↔
      (∃ u , m ≤ p u) ∧ firstPassageTime p m < T := by
  constructor
  · intro hc
    have hh : m ≤ p (cappedBrownianFirstPassage m T p) := by
      grind [cappedBrownianFirstPassage_mem]
    have he := firstPassageTime_eq_capped_of_hit p m T
      ⟨_, cappedBrownianFirstPassage_le .. ,hh⟩
    grind
  · rintro ⟨hh,ht⟩
    have he := firstPassageTime_eq_capped_of_hit p m T
      ⟨firstPassageTime p m,ht.le,firstPassageTime_mem p m hh⟩
    grind

/-- Every preterminal capped hit test is the actual first-hit test on its actual hitting event. -/
theorem brownianPath_capped_hit_setLIntegral_eq (F : ℝ≥0 × BrownianPath → ℝ≥0∞) :
     ∫⁻ p in {p | cappedBrownianFirstPassage m T (driftedBrownianPath a p) < T},
      F (cappedBrownianFirstPassage m T (driftedBrownianPath a p),p) ∂P  =
      ∫⁻ p in {p | (∃ u , m ≤ driftedBrownianPath a p u) ∧
        firstPassageTime (driftedBrownianPath a p) m < T},
        F (firstPassageTime (driftedBrownianPath a p) m,p) ∂P := by
  rw [show {p  | cappedBrownianFirstPassage .. < T} =
      {p | (∃ u , m ≤ driftedBrownianPath a p u) ∧
        firstPassageTime (driftedBrownianPath a p) m < T} by
      grind [cappedBrownianFirstPassage_lt_iff_hit]]
  have hmD : Measurable (driftedBrownianPath a) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  apply setLIntegral_congr_fun ((measurableSet_brownianPath_joint_hit.preimage (measurable_const.prodMk hmD)).inter
                                  (measurableSet_lt (measurable_coe_nnreal_real.comp ((measurable_firstPassageTime m).comp hmD)) measurable_const))
  intro p hp
  have hh := firstPassageTime_eq_capped_of_hit _ m T
    ⟨_,hp.2.le,firstPassageTime_mem _ m hp.1⟩
  grind

include hF hG hm hν in
/-- Infinite-horizon restart and opposite-drift likelihood hold for the entire actual first-hit prefix. -/
theorem brownianPath_oppositeDrift_firstHit_full_lintegral (hB : IsBrownianReal (fun t p => p t) P) :
    (∫⁻ p in {p | ∃ u , m ≤ driftedBrownianPath (-ν) p u},
      F (positiveDriftFirstHitSegment (-ν) m p)*
        G (driftedBrownianPath (-ν) (brownianShiftPath
          (firstPassageTime (driftedBrownianPath (-ν) p) m) p)) ∂P) =
      ENNReal.ofReal (Real.exp (-2*ν*m))*
        (∫⁻ p, F (positiveDriftFirstHitSegment ν m p) ∂P)*
        ∫⁻ q, G (driftedBrownianPath (-ν) q) ∂P := by
  let E (a : ℝ) := {p | ∃ u , m ≤ driftedBrownianPath a p u}
  let S (a : ℝ) (n : ℕ) := {p | (∃ u , m ≤ driftedBrownianPath a p u) ∧
                             firstPassageTime (driftedBrownianPath a p) m < n+1}
  have hmono a : Monotone (S a) := by
    intro n k hnk p hp
    have hnk' : n+1 ≤ (k : ℝ≥0)+1 := by gcongr
    grind
  have hunion a :  ⋃ n, S a n  = E a := by
    ext p
    simp only [S,E,mem_iUnion,mem_ofPred_eq]
    constructor
    · grind
    · intro hh
      obtain ⟨n,hn⟩ := exists_nat_gt (firstPassageTime (driftedBrownianPath a p) m)
      exact ⟨n,hh,(show firstPassageTime .. < (n : ℝ≥0) by assumption).trans (lt_add_one _)⟩
  let J : BrownianPath → ℝ≥0∞ := fun p => F (positiveDriftFirstHitSegment (-ν) m p)*
    G (driftedBrownianPath (-ν) (brownianShiftPath (firstPassageTime (driftedBrownianPath (-ν) p) m) p))
  let K (p : BrownianPath) := F (positiveDriftFirstHitSegment ν m p)
  let L  := ENNReal.ofReal (Real.exp (-2*ν*m))
  let C  := ∫⁻ q, G (driftedBrownianPath (-ν) q) ∂P
  have he n :  ∫⁻ p in S (-ν) n, J p ∂P  = L*(∫⁻ p in S ν n, K p ∂P)*C := by
    have hh := brownianPath_oppositeDrift_firstHit_marked_future_lintegral P ν m hm (n+1) hF hG hB
    have hleft := brownianPath_capped_hit_setLIntegral_eq P (-ν) m (n+1)
      fun z => F (z.1,stopBrownianPath (driftedBrownianPath (-ν) z.2) z.1)*
       G (driftedBrownianPath (-ν) (brownianShiftPath z.1 z.2))
    have hright := brownianPath_capped_hit_setLIntegral_eq P ν m (n+1)
      fun z => F (z.1,stopBrownianPath (driftedBrownianPath ν z.2) z.1)
    aesop
  have hEp : P.restrict (E ν) = P := Measure.restrict_eq_self_of_ae_mem
    (brownianPath_positiveDrift_hits_ae m hν hB)
  calc
    _ = ⨆ n, ∫⁻ p in S (-ν) n, J p ∂P := by
      change  ∫⁻ p in E _, J p ∂P  = _
      rw [← hunion _]
      exact setLIntegral_iUnion_of_directed J (hmono _).directed_le
    _ = ⨆ n, L*(∫⁻ p in S ν n, K p ∂P)*C := by simp_rw [he]
    _ = L*(⨆ n, ∫⁻ p in S ν n, K p ∂P)*C := by rw [← ENNReal.iSup_mul,← ENNReal.mul_iSup]
    _ = L*(∫⁻ p in E ν, K p ∂P)*C := by
      rw [← setLIntegral_iUnion_of_directed K (hmono ν).directed_le,hunion ν]
    _ = _ := by grind

/-- Staying strictly below a constant level is a measurable whole-path event. -/
theorem measurableSet_brownianPath_below (ε : ℝ) :
    MeasurableSet {p : BrownianPath | ∀ t , p t < ε} := by
  convert (measurableSet_brownianPath_joint_hit.preimage
  (measurable_const.prodMk measurable_id : Measurable fun p : BrownianPath => (ε,p))).compl using 1
  grind

/-- The actual law of negative-drift Brownian motion conditioned below a positive upper level. -/
def brownianBelowConditionedLaw (P : Measure BrownianPath) (ν ε : ℝ) :
    Measure BrownianPath :=
  (ENNReal.ofReal (conditionedH ν ε))⁻¹ •
    (P.restrict {p | ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < ε}).map (driftedBrownianPath (-ν))

include hν hε in
/-- The actual upper-conditioned future law is normalized, without an entrance-law assumption. -/
theorem isProbabilityMeasure_brownianBelowConditionedLaw (hB : IsBrownianReal (fun t p => p t) P) :
    IsProbabilityMeasure (brownianBelowConditionedLaw P ν ε) := by
  have hh : 0 < conditionedH ν ε := by
    rw [conditionedH,ite_eq_right hν.ne']
    simp_all
  have hn  := ne_of_gt (ENNReal.ofReal_pos.mpr hh)
  have hmD : Measurable (driftedBrownianPath (-ν)) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  refine ⟨?_⟩
  rw [brownianBelowConditionedLaw,Measure.smul_apply,smul_eq_mul,Measure.map_apply hmD MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    show P _ = ENNReal.ofReal (conditionedH ν ε) by
      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
      have hM := aemeasurable_driftedBrownianMaximum hν hB
      have hzero : P.map (driftedBrownianMaximum ν) {ε} = 0 := by
        rw [brownianPath_globalMaximum_map hν hB]
        let _ := noAtoms_brownianMaximumReferenceLaw (ν := ν)
        simp
      have hne : ∀ᵐ x ∂P.map (driftedBrownianMaximum ν), x ≠ ε := by
        simpa only [ae_iff,Classical.not_not,Set.ofPred_eq_eq_singleton] using hzero
      have hi : P.map (driftedBrownianMaximum ν) (Ici ε) =
          P.map (driftedBrownianMaximum ν) (Ioi ε) := by
        apply measure_congr
        filter_upwards [hne] with x hx
        grind
      have he : {p  | ∀ t : ℝ≥0, driftedBrownianPath (-ν) p t < ε} =ᵐ[P]
          driftedBrownianMaximum ν ⁻¹' Iio ε := by
        filter_upwards [brownianPath_negativeDrift_maximum_attained_ae hν hB] with p hp
        apply propext
        constructor
        · intro hh
          obtain ⟨σ,hσ⟩ := hp.2
          have hs := hh σ
          change p σ+ -ν *(σ : ℝ) < ε at hs
          grind
        · intro hh t
          have ht := le_csSup hp.1 (mem_range_self t)
          change driftedBrownianMaximum .. < ε at hh
          change p t+ -ν *(t : ℝ) < ε
          have hh' : p t-ν*(t : ℝ) < ε := ht.trans_lt hh
          linarith
      rw [measure_congr he,← Measure.map_apply_of_aemeasurable hM measurableSet_Iio,
        ← compl_Ici,prob_compl_eq_one_sub measurableSet_Ici,hi,
        brownianPath_globalMaximum_Ioi hν hB hε.le, conditionedH,ite_eq_right hν.ne',ENNReal.ofReal_sub 1 (by positivity),ENNReal.ofReal_one],ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top]

include hG

/-- Every test of the upper-conditioned law is its exact normalized avoidance integral. -/
theorem lintegral_brownianBelowConditionedLaw :
     ∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε  =
      (ENNReal.ofReal (conditionedH ν ε))⁻¹*
        ∫⁻ q in {q | ∀ t , driftedBrownianPath (-ν) q t < ε},
          G (driftedBrownianPath (-ν) q) ∂P := by
  have hmD : Measurable (driftedBrownianPath (-ν)) :=
    continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
  simp [brownianBelowConditionedLaw, lintegral_map hG hmD]

include hν hε

/-- Conditioning below the band edge restores its exact harmonic mass for every nonnegative test. -/
theorem brownianPath_below_lintegral_eq_conditioned :
     ∫⁻ q in {q | ∀ t , driftedBrownianPath (-ν) q t < ε},
      G (driftedBrownianPath (-ν) q) ∂P  =
      ENNReal.ofReal (conditionedH ν ε)*∫⁻ q, G q ∂brownianBelowConditionedLaw P ν ε := by
  rw [lintegral_brownianBelowConditionedLaw P ν ε hG,← mul_assoc,
    ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (by
      rw [conditionedH,ite_eq_right hν.ne']
      simp_all))) ENNReal.ofReal_ne_top,one_mul]

end DOZZ.Proofs
