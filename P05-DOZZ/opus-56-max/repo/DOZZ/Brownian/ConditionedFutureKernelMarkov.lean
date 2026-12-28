module

public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Fin.Tuple
import DOZZ.Brownian.ConditionedKernelShiftedRatio
import DOZZ.Brownian.Barrier.KilledEndpoint
import DOZZ.Statements.FourPoint.FourPointT
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Martingale.OptionalStopping
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.ConditionedFDDMeasure
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import DOZZ.Statements.GFFStructure.DiskGreenKernel
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace DOZZ.Proofs

variable {α : Type*} {ν : ℝ} {P : Measure BrownianPath} (n : ℕ) {t : ℝ≥0} (a : ℝ)
  (ht : 0 < (t : ℝ)) (ha : 0 < a) (ds : Fin n → ℝ≥0) (c : ℝ) (hc : 0 < c) {s : ℝ≥0}
  {offsets : Fin n → ℚ} (hds : ∀ i, 0 < ds i) (hOffsetsPos : ∀ i, 0 < (offsets i : ℝ))

/-- Every raw-past event can be retained while integrating a jointly measurable past/future test. -/
theorem brownianPath_past_event_restart_lintegral {E : Type*} [MeasurableSpace E] (hB : IsBrownianReal (fun t p => p t) P) {A : Set BrownianPath} (hA : MeasurableSet[brownianRawFiltration (fun u p => p u)
      (fun u => ContinuousMap.measurable_eval u) s] A) {X : BrownianPath → E} (hX : Measurable[brownianRawFiltration (fun u p => p u)
      (fun u => ContinuousMap.measurable_eval u) s] X) {F : E × BrownianPath → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p in A, F (X p,brownianShiftPath s p) ∂P) =
      ∫⁻ p in A, ∫⁻ q, F (X p,q) ∂P ∂P := by
  classical
  let I : BrownianPath → ℝ≥0∞ := A.indicator fun _ => 1
  let J (z : (E × ℝ≥0∞) × BrownianPath) := z.1.2*F (z.1.1,z.2)
  have hh := brownianPath_deterministic_restart_lintegral (P := P) (X := fun p => (X p,I p)) (F := J) s hB (by fun_prop) (by fun_prop)
  have hAg : MeasurableSet A := (brownianRawFiltration ..).le s A hA
  have he p q : J ((X p,I p),q) = A.indicator (fun p => F (X p,q)) p := by
    by_cases hp : p ∈ A <;> simp only [J,I,Set.indicator_apply,hp,ite_true,ite_false,one_mul,zero_mul]
  have hl : (fun p => J ((X p,I p),brownianShiftPath s p)) = A.indicator
      (fun p => F (X p,brownianShiftPath s p)) := by
    funext p
    exact he ..
  have hr : (fun p => ∫⁻ q, J ((X p,I p),q) ∂P) = A.indicator
      (fun p => ∫⁻ q, F (X p,q) ∂P) := by
    funext p
    by_cases hp : p ∈ A
    · simp_all
    simp_all
  simp_all

/-- The first-hit clock of a future path is jointly measurable in that future and its remaining level. -/
theorem measurable_firstPassageTime_drift_joint :
    Measurable  fun z : ℝ × BrownianPath => firstPassageTime (driftedBrownianPath a z.2) z.1  := measurable_firstPassageTime_joint.comp (measurable_fst.prodMk (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_snd)))

/-- Absolute observation times obtained from a finite tuple of elapsed times. -/
def brownianFirstHitTimes : (n : ℕ) → (Fin n → ℝ≥0) → Fin n → ℝ≥0
  | 0, _ => fun i => Fin.elim0 i
  | n+1, ds => Fin.cons (ds 0) (fun i => ds 0+brownianFirstHitTimes n (Fin.tail ds) i)

/-- The horizon of a finite tuple of elapsed times. -/
def brownianFirstHitHorizon : (n : ℕ) → (Fin n → ℝ≥0) → ℝ≥0
  | 0, _ => 0
  | n+1, ds => ds 0+brownianFirstHitHorizon n (Fin.tail ds)

/-- Remaining-level samples at all the finite deterministic observation times. -/
def brownianFirstHitSamples (n : ℕ) (ds : Fin n → ℝ≥0) (a c : ℝ) (p : BrownianPath) : Fin n → ℝ :=
  fun i => c-(p (brownianFirstHitTimes n ds i)+a*(brownianFirstHitTimes n ds i : ℝ))

/-- Inserting a scalar at the beginning of a finite real tuple is jointly measurable. -/
theorem measurable_fin_cons_real :
    Measurable (fun z : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ : Fin (n+1) => ℝ) z.1 z.2) := by
  fun_prop

/-- The actual deterministic sample tuple splits into the first remaining level and shifted future samples. -/
theorem brownianFirstHitSamples_cons (ds : Fin (n+1) → ℝ≥0) (p : BrownianPath) :
    brownianFirstHitSamples (n+1) ds a c p = Fin.cons (c-(p (ds 0)+a* ds 0 ))
      (brownianFirstHitSamples n (Fin.tail ds) a (c-(p (ds 0)+a* ds 0 )) (brownianShiftPath (ds 0) p)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [brownianFirstHitSamples,brownianFirstHitTimes,Fin.cons_succ]
    change c-(p (ds 0+_)+
      a*((ds 0+_ : _) : ℝ)) =
       _ -( _-_ +
        _)
    push_cast
    ring_nf

/-- The killed/hitting iterated integral for a finite deterministic sample tuple and its absolute lifetime. -/
def brownianFirstHitFiniteIntegral (a : ℝ) :
    (n : ℕ) → (Fin n → ℝ≥0) → ℝ → (((Fin n → ℝ) × ℝ) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, c, H => ∫⁻ t, ENNReal.ofReal (brownianFirstHitDensity a c t)*H ((fun i : Fin 0 => Fin.elim0 i),t)
  | n+1, ds, c, H => ∫⁻ y, ENNReal.ofReal (brownianKilledTransitionPDF (-a) (ds 0) c y)*
      brownianFirstHitFiniteIntegral a n (Fin.tail ds) y
        (fun z => H (Fin.cons y z.1,(ds 0 : ℝ)+z.2))

include ha hc in
/-- The actual pre-hit remaining state and full Brownian future have the killed-state density times the original future path law. -/
theorem brownianPath_firstHit_state_future_lintegral (hB : IsBrownianReal (fun t p => p t) P) (hs : s ≠ 0) (J : ℝ × BrownianPath → ℝ≥0∞) (hJ : Measurable J) :
    (∫⁻ p in {p  | s < firstPassageTime (driftedBrownianPath a p) c},
      J (c-(p s+a*s),brownianShiftPath s p) ∂P) =
      ∫⁻ y, ENNReal.ofReal (brownianKilledTransitionPDF (-a) s c y)*∫⁻ q, J (y,q) ∂P := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [Measure.restrict_congr_set ((show {p  | s < firstPassageTime ..} =ᵐ[P]
                                {p  | ∀ u : ℝ≥0, u ≤ s → p u+a*u < c} by
                                filter_upwards [brownianPath_positiveDrift_hits_ae c ha hB] with p hp
                                exact propext (show s < firstPassageTime .. ↔ ∀ u : ℝ≥0, u ≤ s → ( driftedBrownianPath ..  : BrownianPath) u < c by
                                    rw [← not_le,firstPassageTime_le_iff]
                                    grind)).trans (show {p : BrownianPath | ∀ u : ℝ≥0, u ≤ s → p u+a*(u : ℝ) ≤ c} =ᵐ[P] {p | ∀ u : ℝ≥0, u ≤ s → p u+a*(u : ℝ) < c} by
      have hn : ∀ᵐ p ∂P,  ⨆ u : Iic s, driftedBrownianPath a p u  ≠ c := by
        rw [ae_iff]
        exact (by
      let E : Set BrownianPath := {p |  ⨆ u : Iic s, p u  = c}
      have hE : MeasurableSet E := measurableSet_eq_fun ((measurable_brownianPath_runningMaximum s).mono
                                                           ((brownianRawFiltration _ fun t => ContinuousMap.measurable_eval t).le s) le_rfl) measurable_const
      have hmStop := measurable_stopBrownianPath_fixed s
      rw [show P _ = brownianFiniteTilt P a s E by
          calc
            _ = (P.map _) E := by
              rw [Measure.map_apply (show Measurable  fun p => stopBrownianPath (driftedBrownianPath a p) s  from hmStop.comp (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))) hE]
              simp [E, brownianPath_runningMaximum_stop]
            _ = ((brownianFiniteTilt P a s).map _) E := by
              rw [brownianFiniteTilt_stoppedPath_map a s hs hB.toIsPreBrownianReal]
            _ = _ := by
              simp [Measure.map_apply hmStop hE, E, brownianPath_runningMaximum_stop]]
      exact (show brownianFiniteTilt P a s ≪ P from withDensity_absolutelyContinuous _ _) (brownianPath_runningMaximum_atom_zero s hc hs hB))
      filter_upwards [hn] with p hp
      apply propext
      constructor
      · intro h u hu
        exact (le_ciSup (brownianPath_Iic_bddAbove ..) ⟨u,hu⟩).trans_lt (lt_of_le_of_ne ((brownianPath_barrier_iff_runningMaximum ..).mp h) hp)
      grind).symm)]
  exact (brownianPath_past_event_restart_lintegral hB (by
      have hm := (measurableSet_brownianPath_drift_barrier a c s).preimage (measurable_stopBrownianPath_raw s)
      have he : (fun p  => stopBrownianPath p s) ⁻¹'
          {p  | ∀ u : ℝ≥0, u ≤ s → p u+a*u ≤ c} =
          {p  | ∀ u : ℝ≥0, u ≤ s → p u+a*u ≤ c} := by
        ext p
        apply forall_congr'
        intro u
        apply imp_congr_right
        intro hu
        change  p _+_ ≤ c  ↔ _
        grind
      measurability) (measurable_const.sub ((measurable_brownianPath_eval_raw s le_rfl).add measurable_const)) hJ).trans (by
      have hF : Measurable  fun y => ∫⁻ q, J (y,q) ∂P  :=  Measurable.lintegral_prod_right  hJ 
      have hm : Measurable  fun p : BrownianPath => c-(p s+a*(s : ℝ))  :=
        measurable_const.sub ((ContinuousMap.measurable_eval s).add measurable_const)
      calc
        _ = ∫⁻ y, ( fun y => ∫⁻ q, J (y,q) ∂P  : ℝ → ℝ≥0∞) y ∂volume.withDensity  fun y => ENNReal.ofReal (brownianKilledTransitionPDF (-a) s c y)  := (lintegral_map hF hm).symm.trans (by rw [show (P.restrict {p  | ∀ u : ℝ≥0, u ≤ s → p u+a*(u : ℝ) ≤ c}).map (fun p => c-(p s+a*(s : ℝ))) = volume.withDensity  fun y => ENNReal.ofReal (brownianKilledTransitionPDF (-a) s c y)  by
                                                                                                                                                                                                have hm : Measurable  fun p : BrownianPath => p s+a*(s : ℝ)  :=
                                                                                                                                                                                                  (ContinuousMap.measurable_eval s).add measurable_const
                                                                                                                                                                                                have he := brownianPath_lowerKilled_endpoint_map_eq_upper (-a) s c hB
                                                                                                                                                                                                rw [neg_neg,Measure.map_map (by fun_prop) hm] at he
                                                                                                                                                                                                simp only [Function.comp_def] at he
                                                                                                                                                                                                rw [← he]
                                                                                                                                                                                                apply brownianPath_lowerKilled_endpoint_map <;> assumption])
        _ = _ := lintegral_withDensity_eq_lintegral_mul volume
           ((measurable_brownianKilledTransitionPDF (-a) s).comp
            (measurable_const.prodMk measurable_id)).ennreal_ofReal  hF)

/-- The actual finite sample tuple and first-hit lifetime are jointly measurable in level and path. -/
theorem measurable_brownianFirstHitObservation :
    Measurable  fun z : ℝ × BrownianPath =>
      (brownianFirstHitSamples n ds a z.1 z.2,(firstPassageTime (driftedBrownianPath a z.2) z.1 : ℝ))  :=
  (show Measurable _ by
      apply measurable_pi_iff.mpr
      intro i
      apply measurable_fst.sub <;> fun_prop).prodMk
    (NNReal.continuous_coe.measurable.comp (measurable_firstPassageTime_drift_joint a))

/-- Prepending a sampled state and translating the lifetime clock is jointly measurable. -/
theorem measurable_brownianFirstHit_prepend :
    Measurable (fun z : ℝ × ((Fin n → ℝ) × ℝ) =>
      (Fin.cons (α := fun _ : Fin (n+1) => ℝ) z.1 z.2.1,s+z.2.2)) := by
  fun_prop

include ha hc hds in
/-- Every actual finite pre-hit sample tuple together with the absolute first-hit lifetime has the full iterated killed/hitting density law. -/
theorem brownianPath_firstHit_finite_lintegral (hB : IsBrownianReal (fun t p => p t) P) {H : ((Fin n → ℝ) × ℝ) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p in {p : BrownianPath | brownianFirstHitHorizon n ds < firstPassageTime (driftedBrownianPath a p) c},
      H (brownianFirstHitSamples n ds a c p,(firstPassageTime (driftedBrownianPath a p) c : ℝ)) ∂P) =
      brownianFirstHitFiniteIntegral a n ds c H := by
  classical
  induction n generalizing c with
  | zero =>
      rw [Measure.restrict_congr_set (by
          filter_upwards [brownianPath_positiveDrift_firstHit_ae c ha hB hc] with p hp
          exact propext ⟨fun _ => mem_univ p,fun _ => hp.1⟩),Measure.restrict_univ]
      have hempty p : brownianFirstHitSamples 0 ds a c p = (fun i  => (Fin.elim0 i : ℝ)) := by
        funext i
        exact Fin.elim0 i
      simp only [hempty,brownianFirstHitFiniteIntegral]
      exact brownianPath_positiveDrift_firstHit_density_lintegral c ha hc hB (hH.comp (measurable_const.prodMk measurable_id))
  | succ n ih =>
      let J : ℝ × BrownianPath → ℝ≥0∞ := fun z =>
        if brownianFirstHitHorizon n (Fin.tail ds) < firstPassageTime (driftedBrownianPath a z.2) z.1 then
          H (Fin.cons z.1 (brownianFirstHitSamples n (Fin.tail ds) a z.1 z.2),
            (ds 0 : ℝ)+(firstPassageTime (driftedBrownianPath a z.2) z.1 : ℝ)) else 0
      have hmτ : Measurable (fun p : BrownianPath => firstPassageTime (driftedBrownianPath a p) c) :=
        (measurable_firstPassageTime c).comp
          (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
      rw [show (∫⁻ p in {p  | brownianFirstHitHorizon _ ds < firstPassageTime _ c},
          H _ ∂P) =
          ∫⁻ p in {p  | ds 0 < firstPassageTime _ c},
            J (c-(p (ds 0)+a*(ds 0 : ℝ)),brownianShiftPath (ds 0) p) ∂P by
          rw [← lintegral_indicator (measurableSet_lt measurable_const hmτ),← lintegral_indicator (measurableSet_lt measurable_const hmτ)]
          exact lintegral_congr_ae (show (fun p => if brownianFirstHitHorizon (n+1) ds < firstPassageTime (driftedBrownianPath a p) c then H (brownianFirstHitSamples (n+1) ds a c p,(firstPassageTime (driftedBrownianPath a p) c : ℝ)) else 0) =ᵐ[P] (fun p => if ds 0 < firstPassageTime (driftedBrownianPath a p) c then if brownianFirstHitHorizon n (Fin.tail ds) < firstPassageTime (driftedBrownianPath a (brownianShiftPath (ds 0) p)) (c-(p (ds 0)+a*(ds 0 : ℝ))) then H (Fin.cons (c-(p (ds 0)+a*(ds 0 : ℝ))) (brownianFirstHitSamples n (Fin.tail ds) a (c-(p (ds 0)+a*(ds 0 : ℝ))) (brownianShiftPath (ds 0) p)), (ds 0 : ℝ)+(firstPassageTime (driftedBrownianPath a (brownianShiftPath (ds 0) p)) (c-(p (ds 0)+a*(ds 0 : ℝ))) : ℝ)) else 0 else 0) by
              classical
              filter_upwards [(show ∀ᵐ p ∂P, (ds 0) < firstPassageTime (driftedBrownianPath a p) c → firstPassageTime (driftedBrownianPath a p) c = (ds 0)+firstPassageTime (driftedBrownianPath a (brownianShiftPath (ds 0) p)) (c-(p (ds 0)+a*((ds 0) : ℝ))) by
                  filter_upwards [brownianPath_positiveDrift_hits_ae c ha hB] with p hp hs
                  have he := firstPassageTime_eq_add_shift (ds 0) hp hs
                  rw [brownianShiftPath_drift] at he
                  assumption)] with p hp
              by_cases hpre : ds 0 < firstPassageTime (driftedBrownianPath a p) c
              · rw [ite_eq_left hpre]
                simp only [show brownianFirstHitHorizon (n+1) ds < firstPassageTime (driftedBrownianPath a p) c ↔
                    brownianFirstHitHorizon n (Fin.tail ds) <
                      firstPassageTime (driftedBrownianPath a (brownianShiftPath (ds 0) p)) (c-(p (ds 0)+a*(ds 0 : ℝ))) by
                    rw [brownianFirstHitHorizon,hp hpre]
                    simp,brownianFirstHitSamples_cons]
                simp_all
              · have hg : ¬ brownianFirstHitHorizon (n+1) ds < firstPassageTime (driftedBrownianPath a p) c := by
                  intro hg
                  have hh : ds 0 ≤ brownianFirstHitHorizon _ ds := le_add_of_nonneg_right  zero_le 
                  grind
                grind),brownianPath_firstHit_state_future_lintegral a ha c hc hB (ne_of_gt (hds 0)) J (by
          classical
          apply Measurable.ite (measurableSet_lt measurable_const (measurable_firstPassageTime_drift_joint a))
          · exact (hH.comp (measurable_brownianFirstHit_prepend (s := ((ds 0) : ℝ≥0)) n)).comp
              (measurable_fst.prodMk (measurable_brownianFirstHitObservation n a ((Fin.tail ds) : Fin n → ℝ≥0)))
          fun_prop)]
      change (∫⁻ y, ENNReal.ofReal _*∫⁻ q, J _ ∂P) =
        ∫⁻ y, ENNReal.ofReal (brownianKilledTransitionPDF (-a) (ds 0) c y)*
          brownianFirstHitFiniteIntegral a n _ y fun z => H (Fin.cons y z.1,(ds 0 : ℝ)+z.2)
      apply lintegral_congr
      intro y
      by_cases hy : 0 < y
      · congr 1
        have hqt : Measurable (fun q : BrownianPath => firstPassageTime (driftedBrownianPath a q) y) :=
          (measurable_firstPassageTime y).comp
            (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))
        rw [show (fun q => J _) =
            {q  | brownianFirstHitHorizon n _ < firstPassageTime _ y}.indicator
              (fun q => H (Fin.cons y (brownianFirstHitSamples n (Fin.tail ds) a y q),
                (ds 0)+(firstPassageTime (driftedBrownianPath a q) y))) by rfl,lintegral_indicator (measurableSet_lt measurable_const hqt)]
        exact ih _ y hy (fun i => hds i.succ)
          ((hH.comp (measurable_brownianFirstHit_prepend n)).comp
            (measurable_const.prodMk measurable_id))
      · simp only [brownianKilledTransitionPDF,hy,and_false,ite_false,ENNReal.ofReal_zero,zero_mul]

/-- Positive elapsed times give positive deterministic observation times. -/
theorem brownianFirstHitTimes_pos (n : ℕ) (ds : Fin n → ℝ≥0) (hds : ∀ i, 0 < ds i) (i : Fin n) :
    0 < brownianFirstHitTimes n ds i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      refine Fin.cases (hds 0) (fun j => ?_) i
      exact (hds 0).trans_le (le_add_of_nonneg_right  zero_le )

/-- The last observation time is exactly the complete elapsed-time horizon. -/
theorem brownianFirstHitTimes_last (ds : Fin (n+1) → ℝ≥0) :
    brownianFirstHitTimes (n+1) ds (Fin.last n) = brownianFirstHitHorizon (n+1) ds := by
  induction n with
  | zero => simp [brownianFirstHitTimes, brownianFirstHitHorizon]
  | succ n ih =>
      change ds 0+brownianFirstHitTimes _ _ (Fin.last n) = ds 0+_
      grind

include hds in
/-- The finite absolute observation times are strictly ordered when all elapsed times are positive. -/
theorem strictMono_brownianFirstHitTimes :
    StrictMono (brownianFirstHitTimes n ds) := by
  induction n with
  | zero => intro i; simp
  | succ n ih =>
      change StrictMono (Fin.cons (ds 0) fun i => ds 0+_)
      rw [Fin.strictMono_cons]
      constructor
      · intro i
        have hp := brownianFirstHitTimes_pos n (Fin.tail ds) (fun j => hds j.succ) i
        grind
      · intro i j hij
        bound

/-- The literal finite sample/lifetime map is measurable on the original continuous-path carrier. -/
theorem measurable_brownianFirstHitObservation_fixed :
    Measurable  fun p  =>
      (brownianFirstHitSamples n ds a c p,(firstPassageTime (driftedBrownianPath a p) c : ℝ))  :=
  (measurable_brownianFirstHitObservation n a ds).comp (measurable_const.prodMk measurable_id)

/-- Strict monotonicity is preserved by concatenating two finite schedules when every value in
the first block precedes every value in the second. -/
theorem strictMono_finAppend_of_cross [LinearOrder α] {m : ℕ} {a : Fin m → α} {b : Fin n → α} (ha : StrictMono a) (hb : StrictMono b) (hcross : ∀ i j, a i < b j) : StrictMono (Fin.append a b) := by
  intro i j hij
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      simp
      bound
    | right j =>
      simp_all
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      grind
    | right j =>
      simp
      apply hb
      grind

include ht hOffsetsPos in
/-- Every finite rational projection of the future kernel, conditioned on the current state,
is the explicit finite Doob transition-chain density. This statement is eventwise, which is the
form needed for measurable future cylinders. -/
theorem conditionedPositiveFutureKernel_finite_projection_eq_density [IsFiniteMeasure P] (hP : IsNegativeConditionedBrownianLaw ν P) (hMono : StrictMono (Fin.append (fun _ : Fin 1 => t)
      (fun i => t + (offsets i : ℝ).toNNReal))) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    ∀ᵐ x ∂P.map (fun p => -(p t)),
      ((conditionedPositiveFutureKernel t P).map
        (fun y i => y (offsets i))) x B =
        ((Kernel.const ℝ (volume : Measure (Fin n → ℝ))).withDensity
          (fun x y => conditionedPositiveFutureVectorDensity ν
            (fun _ : Fin 1 => (t : ℝ)) (fun i => (t : ℝ) + (offsets i : ℝ))
            (fun _ => x) y)) x B := by
  let pastTimes : Fin 1 → ℝ≥0 := fun _ => t
  let offsetTime (i : Fin n) := (offsets i : ℝ).toNNReal
  let futureTimes (i : Fin n) := t + offsetTime i
  let pastVec : BrownianPath → Fin 1 → ℝ := fun p _ => -(p t)
  let futureVec : BrownianPath → Fin n → ℝ := fun p i => -(p (futureTimes i))
  let X (p : BrownianPath) := -(p t)
  let Y : BrownianPath → Fin n → ℝ := fun p i =>
    conditionedPositiveFutureRationalEvals t p (offsets i)
  let futureDensity  :=
    conditionedPositiveFutureVectorDensity ν (fun i => (pastTimes i))
      fun i => (futureTimes i)
  let pastMeasure  :=
    volume.withDensity (conditionedPositiveFDDVectorDensity ν fun i => (pastTimes i))
  let pastKernel : Kernel (Fin 1 → ℝ) (Fin n → ℝ) :=
    (Kernel.const (Fin 1 → ℝ) volume).withDensity futureDensity
  let stateKernel : Kernel ℝ (Fin n → ℝ) :=
    (Kernel.const ℝ volume).withDensity
      fun x => futureDensity fun _ => x
  let project (y : ℚ → ℝ) (i : Fin n) := y (offsets i)
  have hFuturePos i : t < (futureTimes i) := by
    have hq : 0 < (offsetTime i : ℝ) := by
      rw [Real.coe_toNNReal _ (hOffsetsPos i).le]
      grind
    exact lt_add_of_pos_right _ hq
  have htimePos : ∀ i, 0 < ((pastTimes i : ℝ)) := by
    grind
  have hmonoPast : StrictMono pastTimes := by
    intro i j hij
    grind
  have hsplit := negativeConditionedLaw_finitePastFuture_compProd hP htimePos (fun i =>
      lt_of_le_of_lt t.property (hFuturePos i)) hMono
  have hstateMeas : Measurable X := (ContinuousMap.measurable_eval t).neg
  have hpastVecMeas : Measurable pastVec := by
    fun_prop
  have hfutureVecMeas : Measurable futureVec := by
    fun_prop
  have hYMeas : Measurable Y := by
    assumption
  have hPastFDD : P.map pastVec = pastMeasure := negativeConditionedLaw_positiveFDD (n := 1) hP (by norm_num) _ (by assumption) (by assumption)
  have hstateMarginal : P.map X = pastMeasure.map (fun z => z 0) := by
    calc
      _ = (P.map pastVec).map (fun z => z 0) := by
        rw [Measure.map_map (measurable_pi_apply 0) hpastVecMeas]
        rfl
      _ = _ := by grind
  have hpastKernelEq z : pastKernel z = stateKernel (z 0) := by
    have hstateDensityMeas : Measurable (Function.uncurry
        fun x => futureDensity fun _ => x) := by
      change Measurable fun w : ℝ × _ =>
       futureDensity (fun _ : Fin 1 => w.1) w.2
      have hinput : Measurable (fun w : ℝ × (Fin n → ℝ) =>
          ((fun _ : Fin 1 => w.1), w.2)) := by
        fun_prop
      exact (measurable_conditionedPositiveFutureVectorDensity (ν := ν) (fun i => (pastTimes i)) _).comp hinput
    rw [Kernel.withDensity_apply (Kernel.const (Fin 1 → ℝ)
        (volume : Measure (Fin n → ℝ)))
        (measurable_conditionedPositiveFutureVectorDensity (ν := ν) _ _) z,
      Kernel.withDensity_apply (Kernel.const ℝ (volume : Measure (Fin n → ℝ)))
        hstateDensityMeas _]
    rfl
  have : IsSFiniteKernel pastKernel := by
    apply Kernel.IsSFiniteKernel.withDensity
    intro z y
    exact ENNReal.ofReal_ne_top
  have : IsSFiniteKernel stateKernel := by
    apply Kernel.IsSFiniteKernel.withDensity
    intro x y
    exact ENNReal.ofReal_ne_top
  have hpairMap :
      (P.map fun p => (pastVec p, futureVec p)).map
          (fun z => (z.1 0, z.2)) = P.map (fun p => (X p, futureVec p)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hpair : P.map _ = P.map X ⊗ₘ stateKernel := (hpairMap.symm.trans (by grind)).trans ((show (pastMeasure ⊗ₘ pastKernel).map (fun z => (z.1 0, z.2)) = (pastMeasure.map _) ⊗ₘ stateKernel by
                                                                             have hrect (A : Set ℝ) : MeasurableSet A → ∀ (B : Set _), MeasurableSet B →
                                                                                 (pastMeasure ⊗ₘ pastKernel).map (fun z => (z.1 0, z.2)) (A ×ˢ B) =
                                                                                   ((pastMeasure.map fun x => x 0) ⊗ₘ stateKernel) (A ×ˢ B) := by
                                                                               intro hA B hB
                                                                               have hEval : Measurable  fun x : Fin 1 → ℝ => x 0  := measurable_pi_apply 0
                                                                               have hPair : Measurable  fun z : (Fin 1 → ℝ) × (Fin n → ℝ) => (z.1 0, z.2)  :=
                                                                                 hEval.comp measurable_fst |>.prodMk measurable_snd
                                                                               rw [Measure.map_apply hPair (MeasurableSet.prod hA hB), show (fun z : (Fin 1 → ℝ) × (Fin n → ℝ) => (z.1 0, z.2)) ⁻¹'  A ×ˢ B  =
                                                                                   ((fun x : Fin 1 → ℝ => x 0) ⁻¹' A) ×ˢ B by
                                                                                 rfl, Measure.compProd_apply_prod (hA.preimage hEval) hB,
                                                                                 Measure.compProd_apply_prod hA hB, MeasureTheory.setLIntegral_map hA (Kernel.measurable_coe stateKernel hB) hEval]
                                                                               grind
                                                                             let : IsFiniteMeasure ((pastMeasure ⊗ₘ pastKernel).map fun z => (z.1 0, z.2)) := ⟨(by
                                                                           rw [← hsplit, hpairMap]
                                                                           simp)⟩
                                                                             apply MeasureTheory.ext_of_generate_finite _ (by exact (generateFrom_prod (α := ℝ) (β := (Fin n → ℝ))).symm) (by
                                                                                 intro a ha b hb hab
                                                                                 rcases ha with ⟨s, hs, u, hu, rfl⟩
                                                                                 rcases hb with ⟨s', hs', u', hu', rfl⟩
                                                                                 change MeasurableSet s at hs
                                                                                 change MeasurableSet s' at hs'
                                                                                 change MeasurableSet u at hu
                                                                                 change MeasurableSet u' at hu'
                                                                                 refine ⟨s ∩ s', MeasurableSet.inter hs hs', u ∩ u', MeasurableSet.inter hu hu', ?_⟩
                                                                                 grind) ?_ (by simpa using hrect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ)
                                                                             grind).trans (by grind))
  have hpairY : P.map (fun p => (X p, Y p)) = P.map X ⊗ₘ stateKernel := by
    assumption
  have : IsSFiniteKernel stateKernel := by
    assumption
  have hcond : ∀ᵐ x ∂P.map X, condDistrib Y X P x B = stateKernel x B := by
    have hfst : (P.map _).fst = _ := Measure.fst_map_prodMk hstateMeas hYMeas
    have hpairCond : P.map (fun p => (X p, Y p)) =
        (P.map fun p => (X p, Y p)).fst ⊗ₘ stateKernel := by
      grind
    have huniq := eq_condKernel_of_measure_eq_compProd' stateKernel hpairCond hB
    rw [hfst] at huniq
    filter_upwards [huniq] with x hx
    simpa [condDistrib] using hx.symm
  have hprojCond : condDistrib (fun p i => conditionedPositiveFutureRationalEvals t p (offsets i)) (conditionedPositiveStateAt t) P =ᵐ[P.map (conditionedPositiveStateAt t)] (conditionedPositiveFutureKernel t P).map (fun x i => x (offsets i)) := by
      have h := condDistrib_comp (μ := P)
        (hX := (measurable_conditionedPositiveStateAt t).aemeasurable)
        (hY := (measurable_conditionedPositiveFutureRationalEvals t).aemeasurable)
        (f :=  fun x i => x (offsets i) ) (by fun_prop)
      assumption
  have hproj : condDistrib Y X P =ᵐ[P.map X]
      (conditionedPositiveFutureKernel t P).map project := by
    assumption
  have hfutureTimesReal : (fun i => (futureTimes i : ℝ)) =
      (fun i => (t : ℝ) + (offsets i : ℝ)) := by
    funext i
    simp [futureTimes, offsetTime, Real.coe_toNNReal _ (hOffsetsPos i).le]
  filter_upwards [hcond, hproj] with x hxcond hxproj
  grind

/-- Finite measures on a product are equal once their values agree on measurable rectangles. -/
theorem measure_eq_of_prod_rectangles {β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ ν : Measure (α × β)} (hfinite : μ Set.univ < ∞) (hrect : ∀ A, MeasurableSet A → ∀ B, MeasurableSet B →
      μ (A ×ˢ B) = ν (A ×ˢ B)) (huniv : μ Set.univ = ν Set.univ) : μ = ν := by
  let : IsFiniteMeasure μ := ⟨hfinite⟩
  apply MeasureTheory.ext_of_generate_finite (Set.image2 (· ×ˢ ·) {A | MeasurableSet A} {B | MeasurableSet B})  (generateFrom_prod  ).symm  (by
      intro s hs t ht hst
      rcases hs with ⟨A, hA, B, hB, rfl⟩
      rcases ht with ⟨A', hA', B', hB', rfl⟩
      refine ⟨A ∩ A', MeasurableSet.inter hA hA', B ∩ B',
        MeasurableSet.inter hB hB', ?_⟩
      grind) ?_ huniv
  grind

include ht hOffsetsPos

/-- After projecting the stopped history and rational future to any finite ordered schedule, the
joint law factors through the endpoint state. This is the product-rectangle finite-cylinder
factorization that will be extended to the full path history. -/
theorem conditionedPositiveFutureHistory_finite_projection_compProd [IsFiniteMeasure P] (hP : IsNegativeConditionedBrownianLaw ν P) {k : ℕ} {pastTimes : Fin (k + 1) → ℝ≥0} (hPastPos : ∀ i, 0 < (pastTimes i : ℝ)) (hPastBound : ∀ i, pastTimes i ≤ t) (hPastMono : StrictMono pastTimes) (hLast : pastTimes (Fin.last k) = t) (hMonoTotal : StrictMono (Fin.append pastTimes
      (fun i => t + (offsets i : ℝ).toNNReal))) (hMonoEndpoint : StrictMono (Fin.append (fun _ : Fin 1 => t)
      (fun i => t + (offsets i : ℝ).toNNReal))) :
    ((P.map (conditionedPositiveHistory t)) ⊗ₘ
        conditionedPositiveEndpointFutureKernel t P).map
        (fun z => ((fun i => z.1 ⟨pastTimes i, hPastBound i⟩),
          (fun i => z.2 (offsets i))) ) =
      P.map (fun p => ((fun i => -(p (pastTimes i))),
        (fun i => -(p (t + (offsets i : ℝ).toNNReal))))) := by
  classical
  let pastVector : BrownianPath → Fin (k + 1) → ℝ :=
    fun p i => - p (pastTimes i) 
  let futureTimes (i : Fin n) := t + (offsets i : ℝ).toNNReal
  let futureVector : BrownianPath → Fin n → ℝ := fun p i => - p (futureTimes i) 
  let historyProject (h : Set.Iic t → ℝ) (i : Fin (k + 1)) := h ⟨pastTimes i, hPastBound i⟩
  let futureProject (y : ℚ → ℝ) (i : Fin n) := y (offsets i)
  let pairProject (z : (Set.Iic t → ℝ) × (ℚ → ℝ)) := (historyProject z.1, futureProject z.2)
  let g  :=
    conditionedPositiveFutureVectorDensity ν (fun i => (pastTimes i : ℝ))
      fun i => (futureTimes i : ℝ)
  let pastMeasure : Measure (Fin (k + 1) → ℝ) :=
    (volume : Measure (Fin (k + 1) → ℝ)).withDensity (conditionedPositiveFDDVectorDensity ν fun i => (pastTimes i : ℝ))
  let pastKernel : Kernel (Fin (k + 1) → ℝ) (Fin n → ℝ) :=
    (Kernel.const (Fin (k + 1) → ℝ) (volume : Measure (Fin n → ℝ))).withDensity g
  let stateKernel : Kernel ℝ (Fin n → ℝ) :=
    (Kernel.const ℝ (volume : Measure (Fin n → ℝ))).withDensity
      fun x => conditionedPositiveFutureVectorDensity ν
       (fun _ : Fin 1 => (t : ℝ)) (fun i => (t : ℝ) + (offsets i : ℝ))
       fun _ => x
  have hpastVectorMeas : Measurable pastVector := by
    fun_prop
  have hhistoryProjectMeas : Measurable historyProject := by
    fun_prop
  have hfutureProjectMeas : Measurable futureProject := by
    fun_prop
  have hpairProjectMeas : Measurable pairProject :=
    hhistoryProjectMeas.comp measurable_fst |>.prodMk
      (hfutureProjectMeas.comp measurable_snd)
  have hfuturePosition : ∀ i, (t : ℝ) < (futureTimes i : ℝ) := by
    simp_all [futureTimes]
  have hPastKernelLast x : pastKernel x = stateKernel (x (Fin.last k)) := by
    change ((Kernel.const _ _).withDensity g) x =
      ((Kernel.const ℝ _).withDensity
        _) _
    rw [Kernel.withDensity_apply _ (measurable_conditionedPositiveFutureVectorDensity (ν := ν) (fun i => (pastTimes i : ℝ)) fun i => (futureTimes i : ℝ)) x, Kernel.withDensity_apply _ (by
        have hinput : Measurable  fun w : ℝ × (Fin n → ℝ) =>
            ( fun _ : Fin 1 => w.1 , w.2)  := by
          fun_prop
        exact (measurable_conditionedPositiveFutureVectorDensity (ν := ν) _ _).comp hinput)
      ..]
    simpa using congrArg
       _  (by
        funext y
        simp [conditionedPositiveFutureVectorDensity, hLast, show (fun i : Fin n => (futureTimes i : ℝ)) =
         fun i => (t : ℝ) + (offsets i : ℝ)  by
            funext i
            simp [futureTimes, Real.coe_toNNReal _ (hOffsetsPos i).le]])
  have : IsSFiniteKernel pastKernel := by
    apply Kernel.IsSFiniteKernel.withDensity
    intro x y
    exact ENNReal.ofReal_ne_top
  have hprojCondB B (hB : MeasurableSet B) :
      ∀ᵐ x ∂P.map _ ,
        ((conditionedPositiveFutureKernel t P).map futureProject) x B =
          stateKernel x B := conditionedPositiveFutureKernel_finite_projection_eq_density n ht hOffsetsPos hP hMonoEndpoint hB
  have hrectangle D : MeasurableSet D → ∀ B, MeasurableSet B →
      (( P.map (conditionedPositiveHistory t)  ⊗ₘ
        conditionedPositiveEndpointFutureKernel t P).map pairProject) (D ×ˢ B) =
      (P.map  fun p => (pastVector p, futureVector p) ) (D ×ˢ B) := by
    intro hD B hB
    rw [Measure.map_apply hpairProjectMeas (MeasurableSet.prod hD hB), show pairProject ⁻¹'  D ×ˢ B  =
        (historyProject ⁻¹' D) ×ˢ (futureProject ⁻¹' B) by rfl, Measure.compProd_apply_prod
      (hD.preimage hhistoryProjectMeas) (hB.preimage hfutureProjectMeas)]
    have hfutureKernelMeas : Measurable  fun h : _ =>
        conditionedPositiveEndpointFutureKernel t P h _  :=
      (Kernel.measurable_coe _ (hB.preimage hfutureProjectMeas)).comp measurable_id
    rw [MeasureTheory.setLIntegral_map
      (hD.preimage hhistoryProjectMeas) hfutureKernelMeas
      (measurable_conditionedPositiveHistory t)]
    have hcondAE : ∀ᵐ p ∂P,
        conditionedPositiveEndpointFutureKernel t P
          (conditionedPositiveHistory t p) (futureProject ⁻¹' B) =
          stateKernel (- p t ) B := by
      filter_upwards [ Filter.Eventually.filter_mono (P.tendsto_ae_map (ContinuousMap.measurable_eval t).neg.aemeasurable) (hprojCondB B hB) ] with p hp
      simp_all [Kernel.map_apply' _ hfutureProjectMeas _ hB, conditionedPositiveEndpointFutureKernel, Kernel.comp_deterministic_eq_comap, conditionedPositiveStateAt]
    calc
      _ =
        ∫⁻ p in pastVector ⁻¹' D,
          stateKernel (pastVector p (Fin.last k)) B ∂P := by
        rw [show conditionedPositiveHistory t ⁻¹' historyProject ⁻¹' D = pastVector ⁻¹' D by rfl]
        exact MeasureTheory.setLIntegral_congr_fun_ae
          (hD.preimage hpastVectorMeas) ((show ∀ᵐ p ∂P,
        conditionedPositiveEndpointFutureKernel t P
          _ _ =
          stateKernel _ B by grind).mono fun _ hp _ => hp)
      _ = ∫⁻ p in pastVector ⁻¹' D, pastKernel (pastVector p) B ∂P := by
        grind
      _ = _ := by
        rw [show P.map (fun p => (pastVector p, futureVector p)) =
            pastMeasure ⊗ₘ pastKernel by grind [negativeConditionedLaw_finitePastFuture_compProd], Measure.compProd_apply_prod hD hB, ← show P.map pastVector = pastMeasure by
            apply negativeConditionedLaw_positiveFDD <;> grind, MeasureTheory.setLIntegral_map hD
          (Kernel.measurable_coe pastKernel hB) hpastVectorMeas]
  exact measure_eq_of_prod_rectangles (by
      simp) hrectangle (by
    simpa using hrectangle Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ)

end DOZZ.Proofs
