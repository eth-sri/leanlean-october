module

public import DOZZ.Brownian.ConditionedFutureKernelMarkov
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.LIntegral
public import DOZZ.Brownian.ConditionedKernelShiftedRatio
public import DOZZ.Brownian.Barrier.KilledEndpoint
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Brownian.ConditionedFDDMeasure
public import DOZZ.Brownian.ConditionedKernelProbability
public import DOZZ.Brownian.ConditionedEntranceProbability
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.CondDistrib
public import DOZZ.Brownian.ReflectionRLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import DOZZ.Brownian.ConditionedKernelGridComparison
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.Order.Floor.Semiring
public import DOZZ.Brownian.Barrier.FirstPassage
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Topology.Hom.ContinuousEval
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Brownian.Williams.ThinBand

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal BigOperators

namespace DOZZ.Proofs

variable (a : ℝ) (x : ℝ) {ν : ℝ} (n : ℕ) (c : ℝ) (μ : Measure ℝ) {ts : Fin (n+1) → ℝ≥0} (q : ℝ)
  {t : ℝ} (ds : Fin n → ℝ≥0) {xs : Fin n → ℝ} {i : Fin n}

/-- The explicit finite killed/hitting density in absolute lifetime coordinates. -/
def brownianFirstHitFinitePDF (a : ℝ) :
    (n : ℕ) → (Fin n → ℝ≥0) → ℝ → (Fin n → ℝ) → ℝ → ℝ≥0∞
  | 0, _, c, _, t => ENNReal.ofReal (brownianFirstHitDensity a c t)
  | n+1, ds, c, xs, t => ENNReal.ofReal (brownianKilledTransitionPDF (-a) (ds 0) c (xs 0))*
      brownianFirstHitFinitePDF a n (Fin.tail ds) (xs 0) (Fin.tail xs) (t-(ds 0 : ℝ))

/-- Nonnegative integration over a finite real tuple separates its first coordinate and tail. -/
theorem brownian_lintegral_fin_cons {F : (Fin (n+1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
     ∫⁻ xs, F xs  = ∫⁻ y, ∫⁻ ys : Fin n → ℝ, F (Fin.cons y ys) := by
  have he := (volume_preserving_piFinSuccAbove _ 0).symm.lintegral_comp hF
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero, cast_eq] at he
  rw [← he]
  exact lintegral_prod _ (hF.comp (measurable_fin_cons_real n)).aemeasurable

/-- With a fixed starting level, the explicit finite density remains jointly measurable in all states and the absolute lifetime. -/
theorem measurable_brownianFirstHitFinitePDF_fixed :
    Measurable  fun z : (Fin n → ℝ) × ℝ => brownianFirstHitFinitePDF a n ds c z.1 z.2  :=
  (show Measurable  fun z : ℝ ×  (Fin n → ℝ) × ℝ  => brownianFirstHitFinitePDF a n ds z.1 z.2.1 z.2.2  by
      induction n with
      | zero =>
          exact (measurable_brownianFirstHitDensity_joint.comp
            (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).ennreal_ofReal
      | succ n ih =>
          exact (((measurable_brownianKilledTransitionPDF _ _).comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)))).ennreal_ofReal).mul
            (by fun_prop)).comp (measurable_const.prodMk measurable_id)

/-- The complete iterated killed/hitting integral equals integration against its explicit finite product density in absolute lifetime coordinates. -/
theorem brownianFirstHitFiniteIntegral_eq_density {H : ((Fin n → ℝ) × ℝ) → ℝ≥0∞} (hH : Measurable H) :
    brownianFirstHitFiniteIntegral a n ds c H =
      ∫⁻ z : (Fin n → ℝ) × ℝ, brownianFirstHitFinitePDF a n ds c z.1 z.2*H z ∂volume.prod volume := by
  induction n generalizing c with
  | zero =>
      have hm : Measurable (fun z : _ => _*H z) :=
        (measurable_brownianFirstHitFinitePDF_fixed a 0 c ds).mul hH
      rw [lintegral_prod_symm _ hm.aemeasurable]
      change (∫⁻ t, ENNReal.ofReal _*H _) = _
      apply lintegral_congr
      intro t
      rw [lintegral_unique]
      have hv : (volume : Measure _) univ = 1 := Measure.pi_empty_univ fun _ : Fin 0 => (volume : Measure ℝ)
      rw [hv,mul_one]
      rfl
  | succ n ih =>
      let W : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (brownianKilledTransitionPDF (-a) (ds 0) c y)
      let K : ℝ → ((Fin n → ℝ) × ℝ) → ℝ≥0∞ := fun y z =>
        brownianFirstHitFinitePDF a n (Fin.tail ds) y z.1 z.2
      let J : ℝ → ((Fin n → ℝ) × ℝ) → ℝ≥0∞ := fun y z =>
        H (Fin.cons y z.1,(ds 0 : ℝ)+z.2)
      have hK (y : ℝ) : Measurable (K y) := measurable_brownianFirstHitFinitePDF_fixed a n y _
      have hJ (y : ℝ) : Measurable (J y) :=
        ((hH.comp (measurable_brownianFirstHit_prepend n)).comp (measurable_const.prodMk measurable_id))
      have hD : Measurable (fun z : _ => _*H z) :=
        (measurable_brownianFirstHitFinitePDF_fixed a _ c ds).mul hH
      calc
        _ = ∫⁻ y, W y*∫⁻ z , K y z*J y z ∂volume.prod volume := by
          change (∫⁻ y, W y*brownianFirstHitFiniteIntegral a n _ y (J y)) = _
          apply lintegral_congr
          intro y
          rw [ih y _ (hJ y)]
        _ = ∫⁻ y, ∫⁻ ys , ∫⁻ u, W y*K y (ys,u)*J y (ys,u) := by
          apply lintegral_congr
          intro y
          rw [← lintegral_const_mul _ (show Measurable (fun z => _*_) from (hK y).mul (hJ y))]
          have hm : Measurable (fun z : _ => W y*(_*_)) :=
            measurable_const.mul ((hK y).mul (hJ y))
          rw [lintegral_prod _ hm.aemeasurable]
          ring_nf
        _ = ∫⁻ y, ∫⁻ ys , ∫⁻ t,
            W y*K y (ys,t-(ds 0 : ℝ))*H (Fin.cons y ys,t) := by
          apply lintegral_congr
          intro y
          apply lintegral_congr
          intro ys
          have he := MeasureTheory.lintegral_add_left_eq_self (μ := volume) (fun t => W y*K y (ys,t-(ds 0 : ℝ))*H (Fin.cons y ys,t)) (ds 0 : ℝ)
          grind
        _ = _ := Eq.trans (by
              rw [brownian_lintegral_fin_cons n (Measurable.lintegral_prod_right (f := fun xs t => brownianFirstHitFinitePDF a _ ds c xs t*H (xs,t)) hD)]
              rfl) (lintegral_prod _ hD.aemeasurable).symm

/-- The actual complete finite observation/lifetime measure has the explicit killed/hitting product density. -/
theorem brownianPath_firstHit_finite_density_map {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) (ha : 0 < a) (hc : 0 < c) (hds : ∀ i, 0 < ds i) :
    (P.restrict {p  | brownianFirstHitHorizon n ds < firstPassageTime (driftedBrownianPath a p) c}).map
      (fun p => (brownianFirstHitSamples n ds a c p,(firstPassageTime (driftedBrownianPath a p) c : ℝ))) =
      (volume.prod volume).withDensity (fun z  => brownianFirstHitFinitePDF a n ds c z.1 z.2) := by
  apply Measure.ext_of_lintegral
  intro H hH
  rw [lintegral_map hH (measurable_brownianFirstHitObservation_fixed ..),
    brownianPath_firstHit_finite_lintegral n a ha ds c hc hds hB hH,
    brownianFirstHitFiniteIntegral_eq_density a n c ds hH,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_brownianFirstHitFinitePDF_fixed ..) hH]
  rfl

/-- Absolute ordered observation times are converted to their elapsed times. -/
def brownianFirstHitElapsed : (n : ℕ) → (Fin n → ℝ≥0) → Fin n → ℝ≥0
  | 0, _ => fun i => Fin.elim0 i
  | _n+1, ts => Fin.cons (ts 0) (fun i => ts i.succ-ts i.castSucc)

/-- Successive cumulative observation times differ by their elapsed time. -/
theorem brownianFirstHitTimes_step (ds : Fin (n+1) → ℝ≥0) :
    brownianFirstHitTimes (n+1) ds i.succ = brownianFirstHitTimes (n+1) ds i.castSucc+ds i.succ := by
  induction n with
  | zero => grind
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · change ds 0+brownianFirstHitTimes _ _ j.succ =
           ds 0+brownianFirstHitTimes _ _ j.castSucc +_
        rw [ih]
        change _+(_+ds j.succ.succ) = _
        ring

/-- Reconstructing cumulative times from the elapsed times recovers every monotone absolute time tuple. -/
theorem brownianFirstHitTimes_elapsed (hts : Monotone ts) :
    brownianFirstHitTimes (n+1) (brownianFirstHitElapsed (n+1) ts) = ts := by
  funext i
  refine Fin.induction ?_ (fun j hj => ?_) i
  · rfl
  · rw [brownianFirstHitTimes_step,hj]
    exact add_tsub_cancel_of_le (hts (Fin.castSucc_le_succ j))

/-- Strictly ordered positive absolute times have strictly positive elapsed times. -/
theorem brownianFirstHitElapsed_pos (n : ℕ) (ts : Fin n → ℝ≥0)
    (ht0 : ∀ i, 0 < ts i) (hts : StrictMono ts) (i : Fin n) :
    0 < brownianFirstHitElapsed n ts i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      refine Fin.cases (ht0 0) (fun j => ?_) i
      change 0 < ts j.succ-ts j.castSucc
      bound

/-- The final horizon reconstructed from ordered absolute times is their last observation time. -/
theorem brownianFirstHitHorizon_elapsed (hts : Monotone ts) :
    brownianFirstHitHorizon (n+1) (brownianFirstHitElapsed (n+1) ts) = ts (Fin.last n) := by
  rw [← brownianFirstHitTimes_last,brownianFirstHitTimes_elapsed n hts]

/-- The explicit finite marked density vanishes when any observed remaining level is nonpositive. -/
theorem brownianFirstHitFinitePDF_of_state_le_zero (hi : xs i ≤ 0) :
    brownianFirstHitFinitePDF a n ds c xs t = 0 := by
  classical
  induction n generalizing c t with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro h0
        simp only [brownianFirstHitFinitePDF,brownianKilledTransitionPDF,not_lt.mpr h0,and_false,ite_false,
          ENNReal.ofReal_zero,zero_mul]
      · intro hj
        rw [brownianFirstHitFinitePDF,ih _ _ hj,mul_zero]

/-- All finite density values are finite ENNReal values, directly from their scalar formulas. -/
theorem brownianFirstHitFinitePDF_ne_top : brownianFirstHitFinitePDF a n ds c xs t ≠ ⊤ := by
  induction n generalizing c t with
  | zero => exact ENNReal.ofReal_ne_top
  | succ n ih =>
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ih (xs 0) (Fin.tail ds))

/-- The Gaussian heat density is jointly continuous in positive elapsed time and state. -/
theorem continuousAt_brownian_heatPDF {T : ℝ≥0} (hT : T ≠ 0) :
    ContinuousAt (fun z  => gaussianPDFReal 0 z.1 z.2) (T,x) := by
  unfold gaussianPDFReal
  fun_prop (disch := positivity)

/-- The first-hit density is jointly continuous in remaining level and positive remaining time. -/
theorem continuousAt_brownianFirstHitDensity_joint (ht : 0 < t) :
    ContinuousAt (fun z  => brownianFirstHitDensity a z.1 z.2) (c,t) := (show ContinuousAt (fun z  => z.1/z.2*(Real.sqrt (2*Real.pi*z.2))⁻¹*
                                                                             Real.exp (-z.1^2/(2*z.2)+a*z.1-a^2*z.2/2)) (c,t) by fun_prop (disch := positivity)).congr_of_eventuallyEq (by
                                                                             filter_upwards [(continuous_snd.tendsto _).eventually (Ioi_mem_nhds ht)] with z hz
                                                                             simp [brownianFirstHitDensity, ite_eq_left hz])

/-- The full-history/rational-future composition measure agrees with the explicit finite-schedule
factorization on every pair of cylinder sets. -/
theorem conditionedPositiveFutureHistoryKernel_cylinder_rectangles {P : Measure BrownianPath} [IsFiniteMeasure P] (hP : IsNegativeConditionedBrownianLaw ν P) (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    ∀ s ∈ MeasureTheory.measurableCylinders (fun _ : Set.Iic t => ℝ),
      ∀ u ∈ MeasureTheory.measurableCylinders (fun _ : ℚ => ℝ),
        P.map (fun p =>
          (conditionedPositiveHistory t p, conditionedPositiveFutureRationalEvals t p))
            (s ×ˢ u) =
          ((P.map (conditionedPositiveHistory t)) ⊗ₘ
            conditionedPositiveEndpointFutureKernel t P) (s ×ˢ u) := by
  intro s hs u hu
  classical
  obtain ⟨I, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders s).mp hs
  obtain ⟨J, T, hT, rfl⟩ := (MeasureTheory.mem_measurableCylinders u).mp hu
  let pastGrid : Finset (Set.Iic t) :=
    I.filter fun i => 0 < (i : ℝ) ∧ (i : ℝ) < (t : ℝ)
  let futureGrid : Finset ℚ := J.filter fun q => 0 < (q : ℝ)
  let pastTimes : Fin (pastGrid.card + 1) → ℝ≥0 := Fin.lastCases t
    fun i => (pastGrid.orderIsoOfFin rfl i).val.val
  let offsets (i : Fin futureGrid.card) := (futureGrid.orderIsoOfFin rfl i).val
  let futureTimes (i : Fin futureGrid.card) := t + (offsets i : ℝ).toNNReal
  have hLast : pastTimes (Fin.last pastGrid.card) = t := by
    grind
  have hPastCast (i : Fin pastGrid.card) :
      pastTimes i.castSucc = (pastGrid.orderIsoOfFin rfl i).val.val := by
    grind
  have hPastPos : ∀ i, 0 < (pastTimes i : ℝ) := by
    intro i
    cases i using Fin.lastCases with
    | last => grind
    | cast i =>
        grind
  have hPastBound : ∀ i, pastTimes i ≤ t := by
    intro i
    cases i using Fin.lastCases with
    | last => grind
    | cast i =>
        grind
  have hPastMono : StrictMono pastTimes := by
    intro i j hij
    cases i using Fin.lastCases with
    | last => grind
    | cast i =>
        cases j using Fin.lastCases with
        | last =>
            grind
        | cast j =>
            simp_all
  have hOffsetsPos : ∀ i, 0 < (offsets i : ℝ) := by
    grind
  have hFutureMono : StrictMono futureTimes := by
    intro i j hij
    aesop
  have hMonoTotal : StrictMono (Fin.append pastTimes futureTimes) :=
    strictMono_finAppend_of_cross _ hPastMono hFutureMono fun i j => lt_of_le_of_lt (hPastBound i) (by
       have hq : 0 < (offsets j : ℝ).toNNReal := by
         simp_all
       grind)
  have hOneMono : StrictMono  fun _ : Fin 1 => t  := by
    intro i j hij
    grind
  have hMonoEndpoint : StrictMono
      (Fin.append (fun _ : Fin 1 => t) futureTimes) :=
    strictMono_finAppend_of_cross _ hOneMono hFutureMono fun _ j => by
       have hq : 0 < (offsets j : ℝ).toNNReal := by
         simp_all
       grind
  let pastProject (h : Set.Iic t → ℝ) (i : Fin (pastGrid.card + 1)) := h ⟨pastTimes i, hPastBound i⟩
  let futureProject (y : ℚ → ℝ) (i : Fin futureGrid.card) := y (offsets i)
  let pairProject (z : (Set.Iic t → ℝ) × (ℚ → ℝ)) := (pastProject z.1, futureProject z.2)
  let readPast : (Fin (pastGrid.card + 1) → ℝ) →  ∀ i : I, ℝ  := fun x i =>
    if h0 : (i : Set.Iic t) = ⟨0, t.property⟩ then 0
    else if ht' : (i : Set.Iic t) = ⟨t, le_rfl⟩ then x (Fin.last pastGrid.card)
    else
      x  ((pastGrid.orderIsoOfFin rfl).symm ⟨i, by
        apply Finset.mem_filter.mpr
        refine ⟨i.property, ?_⟩
        constructor
        · have hi0 : (i : ℝ) ≠ 0 := by
            intro h
            apply h0
            apply Subtype.ext
            exact_mod_cast h
          positivity
        · have hit : (i : ℝ) ≠ (t : ℝ) := by
            intro h
            apply ht'
            apply Subtype.ext
            exact_mod_cast h
          have hibound : (i : ℝ) ≤ (t : ℝ) := by exact_mod_cast i.val.property
          grind
      ⟩).castSucc 
  let readFuture :  (Fin (pastGrid.card + 1) → ℝ) × (Fin futureGrid.card → ℝ)  →  ∀ j : J, ℝ  :=
    fun z j => if hq : 0 < (j : ℝ) then
      z.2 ((futureGrid.orderIsoOfFin rfl).symm ⟨j, by
        grind⟩)
    else z.1 (Fin.last pastGrid.card)
  let readPair (z : (Fin (pastGrid.card + 1) → ℝ) × (Fin futureGrid.card → ℝ)) := (readPast z.1, readFuture z)
  have hPastReadMeas : Measurable readPast := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases h0 : (i : Set.Iic t) = ⟨0, t.property⟩
    · simp [readPast, h0]
    · by_cases ht' : (i : Set.Iic t) = ⟨t, le_rfl⟩
      · simp only [readPast, dite_eq_right h0, dite_eq_left ht']
        exact measurable_pi_apply _
      · simp only [readPast, dite_eq_right h0, dite_eq_right ht']
        exact measurable_pi_apply _
  have hFutureReadMeas : Measurable readFuture := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hq : 0 < (j : ℝ)
    · simp only [readFuture, dite_eq_left hq]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [readFuture, dite_eq_right hq]
      exact (measurable_pi_apply _).comp measurable_fst
  have hReadPairMeas : Measurable readPair := by
    fun_prop
  have hPastProjectMeas : Measurable pastProject := by
    fun_prop
  have hFutureProjectMeas : Measurable futureProject := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply (offsets i)
  have hPairProjectMeas : Measurable pairProject :=
    hPastProjectMeas.comp measurable_fst |>.prodMk
      (hFutureProjectMeas.comp measurable_snd)
  let μhist := P.map (conditionedPositiveHistory t)
  let κhist := conditionedPositiveEndpointFutureKernel t P
  let μpair := μhist ⊗ₘ κhist
  let pathPair (p : BrownianPath) := (fun i => - p (pastTimes i) , fun i => - p (futureTimes i) )
  have hfiniteProjection : μpair.map pairProject = P.map pathPair := by
    simpa [μhist, κhist, pairProject, pastProject, futureProject, pathPair,
      pastTimes, futureTimes] using
       conditionedPositiveFutureHistory_finite_projection_compProd _ ht hOffsetsPos hP hPastPos hPastBound hPastMono hLast hMonoTotal hMonoEndpoint 
  have hReadLeftAE : ∀ᵐ z ∂μpair,
      readPair (pairProject z) =
        (I.restrict z.1, J.restrict z.2) := by
    let hzero (h : Set.Iic t → ℝ) := h ⟨0, t.property⟩
    have hzeroMeas : Measurable hzero :=
      measurable_pi_apply (⟨0, t.property⟩ : Set.Iic t)
    have hzeroAE : ∀ᵐ h ∂μhist, hzero h = 0 := by
      rw [ae_map_iff (measurable_conditionedPositiveHistory t).aemeasurable
        (measurableSet_eq_fun hzeroMeas measurable_const)]
      filter_upwards [hP.2.2.1] with p hp
      change - p 0  = 0
      rw [hp]
      norm_num
    have hzeroPair : ∀ᵐ z ∂μpair, z.1 ⟨0, t.property⟩ = 0 := Measure.ae_compProd_of_ae_fst κhist
                                                         (measurableSet_eq_fun (measurable_pi_apply _) measurable_const) hzeroAE
    have hnonposPair : ∀ᵐ z ∂μpair, ∀ q : J, (q : ℝ) ≤ 0 →
        z.2 q = z.1 ⟨t, le_rfl⟩ := by
      apply ae_all_iff.mpr
      intro q
      by_cases hq : (q : ℝ) ≤ 0
      · have hqae : ∀ᵐ z ∂  P.map (conditionedPositiveHistory t)  ⊗ₘ conditionedPositiveEndpointFutureKernel t P , z.2 (q : ℚ) = z.1 ⟨t, le_rfl⟩ := by
            classical
            let X  := conditionedPositiveStateAt t
            let Y  := conditionedPositiveFutureRationalEvals t
            have hX : Measurable X := (ContinuousMap.measurable_eval t).neg
            have hpathDiag : ∀ᵐ p ∂P, Y p (q : ℚ) = X p := by
              let s : ℝ≥0 := ⟨max ((q : ℚ) : ℝ) 0, by positivity⟩
              filter_upwards with p
              change - p (t + s)  = -_
              rw [show s = 0 by
                  apply Subtype.ext
                  simp [s, max_eq_right hq], add_zero]
            have hdiag : ∀ᵐ z ∂P.map fun p => (X p, Y p), z.2 (q : ℚ) = z.1 := by
              rw [ae_map_iff (hX.prodMk (measurable_conditionedPositiveFutureRationalEvals t : Measurable Y)).aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_fst : MeasurableSet {z : ℝ × (ℚ → ℝ) | z.2 (q : ℚ) = z.1})]
              assumption
            have hstateDiag : ∀ᵐ x ∂P.map X, ∀ᵐ y ∂conditionedPositiveFutureKernel t P x,
                y (q : ℚ) = x := by
              rw [← show  P.map X  ⊗ₘ conditionedPositiveFutureKernel t P =
                P.map _ by exact conditionedPositiveFutureKernel_compProd t] at hdiag
              exact Measure.ae_ae_of_ae_compProd hdiag
            let endpoint (h : Set.Iic t → ℝ) := h ⟨t, le_rfl⟩
            have hendpoint : Measurable endpoint := measurable_pi_apply _
            apply Measure.ae_compProd_of_ae_ae
              (measurableSet_eq_fun (by fun_prop)
                (hendpoint.comp measurable_fst))
            filter_upwards [ by
                have h := Filter.Eventually.filter_mono
                  ((P.map _).tendsto_ae_map hendpoint.aemeasurable)
                  (by rwa [show (P.map (conditionedPositiveHistory t)).map endpoint = P.map X by
                          rw [Measure.map_map hendpoint (measurable_conditionedPositiveHistory t)]
                          rfl])
                assumption ] with h hh
            simpa [conditionedPositiveEndpointFutureKernel, Kernel.comp_deterministic_eq_comap] using hh
        filter_upwards [hqae] with z hz
        intro _
        exact hz
      grind [Filter.Eventually.of_forall]
    filter_upwards [hzeroPair, hnonposPair] with z hz0 hzq
    apply Prod.ext
    · funext i
      by_cases hi0 : (i : Set.Iic t) = ⟨0, t.property⟩
      · simp [readPair, readPast, hi0, hz0]
      · by_cases hit : (i : Set.Iic t) = ⟨t, le_rfl⟩
        · have hpoint :
              (⟨pastTimes (Fin.last pastGrid.card), hPastBound (Fin.last pastGrid.card)⟩ : Set.Iic t) =
                ⟨t, le_rfl⟩ := by
            apply Subtype.ext
            exact_mod_cast hLast
          simp [readPair, readPast, dite_eq_right hi0, pairProject, pastProject, hpoint, ← hit]
        · have hiGrid : (i : Set.Iic t) ∈ pastGrid := by
            apply Finset.mem_filter.mpr
            refine ⟨i.property, ?_⟩
            constructor
            · have hi : (i : ℝ) ≠ 0 := by
                intro h
                apply hi0
                apply Subtype.ext
                exact_mod_cast h
              apply lt_of_le_of_ne <;> positivity
            · have hi : (i : ℝ) ≠ (t : ℝ) := by
                intro h
                apply hit
                apply Subtype.ext
                exact_mod_cast h
              have hibound : (i : ℝ) ≤ (t : ℝ) := by exact_mod_cast i.val.property
              exact lt_of_le_of_ne hibound hi
          let j : Fin pastGrid.card := (pastGrid.orderIsoOfFin rfl).symm ⟨i, hiGrid⟩
          have hj :  pastGrid.orderIsoOfFin rfl j  = ⟨i, hiGrid⟩ :=
            (pastGrid.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiGrid⟩
          have htime : pastTimes j.castSucc = i.val.val := by
            rw [hPastCast]
            apply congrArg <;> grind
          simp [readPair, readPast, dite_eq_right hi0, dite_eq_right hit, pairProject, pastProject, j, htime]
    · funext j
      by_cases hq : 0 < (j : ℝ)
      · have hjGrid : (j : ℚ) ∈ futureGrid :=
          Finset.mem_filter.mpr ⟨j.property, hq⟩
        let i : Fin futureGrid.card := (futureGrid.orderIsoOfFin rfl).symm ⟨j, hjGrid⟩
        have hi :  futureGrid.orderIsoOfFin rfl i  = ⟨j, hjGrid⟩ :=
          (futureGrid.orderIsoOfFin rfl).apply_symm_apply ⟨j, hjGrid⟩
        have hoff : offsets i = j := congrArg Subtype.val hi
        simp_all [readPair, readFuture, pairProject, futureProject, i]
      · simp_all [readPair, readFuture, pairProject, pastProject]
  have hReadRightAE : ∀ᵐ p ∂P,
      readPair (pathPair p) =
        (I.restrict (conditionedPositiveHistory t p),
          J.restrict (conditionedPositiveFutureRationalEvals t p)) := by
    filter_upwards [hP.2.2.1] with p hp0
    apply Prod.ext
    · funext i
      by_cases hi0 : (i : Set.Iic t) = ⟨0, t.property⟩
      · simp [readPair, readPast, hi0, hp0, conditionedPositiveHistory, conditionedPositiveProcessValue]
      · by_cases hit : (i : Set.Iic t) = ⟨t, le_rfl⟩
        · simp_all [readPair, readPast, pathPair, conditionedPositiveHistory, conditionedPositiveProcessValue]
        · have hiGrid : (i : Set.Iic t) ∈ pastGrid := by
            apply Finset.mem_filter.mpr
            refine ⟨i.property, ?_⟩
            constructor
            · have hi : (i : ℝ) ≠ 0 := by
                intro h
                apply hi0
                apply Subtype.ext
                exact_mod_cast h
              apply lt_of_le_of_ne <;> positivity
            · have hi : (i : ℝ) ≠ (t : ℝ) := by
                intro h
                apply hit
                apply Subtype.ext
                exact_mod_cast h
              have hibound : (i : ℝ) ≤ (t : ℝ) := by exact_mod_cast i.val.property
              exact lt_of_le_of_ne hibound hi
          let j : Fin pastGrid.card := (pastGrid.orderIsoOfFin rfl).symm ⟨i, hiGrid⟩
          have hidxSymm :
              (pastGrid.orderEmbOfFin rfl
                ((pastGrid.orderIsoOfFin rfl).symm ⟨i, hiGrid⟩) : Set.Iic t) = i := by
            simp [← Finset.coe_orderIsoOfFin_apply]
          simp [readPair, readPast, pathPair, hi0, hit, hidxSymm, pastTimes, conditionedPositiveHistory, conditionedPositiveProcessValue]
    · funext j
      by_cases hq : 0 < (j : ℝ)
      · have hjGrid : (j : ℚ) ∈ futureGrid :=
          Finset.mem_filter.mpr ⟨j.property, hq⟩
        let i : Fin futureGrid.card := (futureGrid.orderIsoOfFin rfl).symm ⟨j, hjGrid⟩
        have hi :  futureGrid.orderIsoOfFin rfl i  = ⟨j, hjGrid⟩ :=
          (futureGrid.orderIsoOfFin rfl).apply_symm_apply ⟨j, hjGrid⟩
        have hoff : offsets i = j := congrArg Subtype.val hi
        let qtime  := (j : ℝ).toNNReal
        have hreal : (offsets i : ℝ) = (j : ℝ) := by exact_mod_cast hoff
        have hoffTime : (offsets i : ℝ).toNNReal = qtime := by
          simp [qtime, hreal]
        have hqTime :
            (⟨max (j : ℝ) 0, by positivity⟩ : ℝ≥0) = qtime := by
          apply Subtype.ext
          simp [Real.coe_toNNReal', qtime]
        have hfutureEq : futureTimes i = t + qtime := by
          simp [futureTimes, hoffTime]
        simp only [readPair, readFuture, dite_eq_left hq]
        let s : ℝ≥0 := ⟨max (j : ℝ) 0, by positivity⟩
        change - p (futureTimes i)  = - p (t + s) 
        rw [hfutureEq, ← hqTime]
      · have hq0 : (j : ℝ) ≤ 0 := le_of_not_gt hq
        simp only [readPair, readFuture, dite_eq_right hq]
        let s : ℝ≥0 := ⟨max (j : ℝ) 0, by positivity⟩
        have hs : s = 0 := by
          apply Subtype.ext
          simp [s, max_eq_right hq0]
        change - p (pastTimes (Fin.last pastGrid.card))  = - p (t + s) 
        simp [hLast, hs]
  have hmapEventLeft :
      μpair (cylinder I S ×ˢ cylinder J T) =
        (μpair.map pairProject).map readPair (S ×ˢ T) := by
    rw [Measure.map_map hReadPairMeas hPairProjectMeas,
      Measure.map_apply (hReadPairMeas.comp hPairProjectMeas)
        (MeasurableSet.prod hS hT)]
    apply (measure_congr ?_).symm
    filter_upwards [hReadLeftAE] with z hz
    simp [MeasureTheory.cylinder, hz]
  have hmapEventRight :
      P.map (fun p =>
          (conditionedPositiveHistory t p, conditionedPositiveFutureRationalEvals t p))
        (cylinder I S ×ˢ cylinder J T) =
      (P.map pathPair).map readPair (S ×ˢ T) := by
    have hOriginalMeas   := (measurable_conditionedPositiveHistory t).prodMk
                                                                                     (measurable_conditionedPositiveFutureRationalEvals t)
    have hset :
        (fun p =>
          (conditionedPositiveHistory t p, conditionedPositiveFutureRationalEvals t p)) ⁻¹'
             cylinder I S ×ˢ cylinder J T  =ᵐ[P]
         readPair ∘ pathPair  ⁻¹'  S ×ˢ T  := by
      filter_upwards [hReadRightAE] with p hp
      simp [MeasureTheory.cylinder, hp]
    exact ((Measure.map_apply hOriginalMeas (MeasurableSet.prod hS.cylinder hT.cylinder)).trans (measure_congr hset)).trans (by
            rw [Measure.map_map hReadPairMeas (by fun_prop),
              Measure.map_apply (by fun_prop) (MeasurableSet.prod hS hT)])
  grind

/-- A total real-state transition kernel. On positive states it is the explicit conditioned
Doob transition law; on nonpositive states it uses the positive entrance law at time one. -/
def conditionedPositiveTransitionKernelOnReal (ν dt : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ)) (fun x y =>
    if 0 < x then ENNReal.ofReal (conditionedPositiveTransitionDensity ν dt x y)
    else ENNReal.ofReal (conditionedPositiveEntranceDensity ν 1 y))

instance isSFiniteKernel_conditionedPositiveTransitionKernelDensity (ν dt : ℝ) :
    IsSFiniteKernel ((Kernel.const ℝ (volume : Measure ℝ)).withDensity
      (fun x y => if 0 < x then
        ENNReal.ofReal (conditionedPositiveTransitionDensity ν dt x y)
      else ENNReal.ofReal (conditionedPositiveEntranceDensity ν 1 y))) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro x y
  split_ifs <;> simp

theorem measurable_conditionedPositiveTransitionKernelOnReal_density (dt : ℝ) :
    Measurable (Function.uncurry  fun x y =>
      if 0 < x then ENNReal.ofReal (conditionedPositiveTransitionDensity ν dt x y)
      else ENNReal.ofReal (conditionedPositiveEntranceDensity ν 1 y) ) := by
  apply Measurable.ite
  · measurability
  · exact ENNReal.measurable_ofReal.comp
      (measurable_conditionedPositiveTransitionDensity_pair  dt)
  · exact ENNReal.measurable_ofReal.comp
      ((measurable_conditionedPositiveEntranceDensity_arg  1).comp measurable_snd)

theorem cdfGeneralizedQuantile_lt_iff_exists_rat [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile (ProbabilityTheory.cdf μ) u < a ↔
      ∃ q : ℚ, q < a ∧ u ≤ ProbabilityTheory.cdf μ q := by
  let F := ProbabilityTheory.cdf μ
  let S  := {y | u ≤ F y}
  change sInf S < a ↔ _
  constructor
  · intro hqa
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hqa
    have hqF : u ≤ F q := by
      by_contra hnot
      have hqLower : (q : ℝ) ≤ sInf S := by
        apply le_csInf (by
            obtain ⟨y, hy⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu1))
            exact ⟨y, le_of_lt (hy y le_rfl)⟩)
        intro y hy
        change u ≤ _ at hy
        by_contra hyq
        have hmono := ProbabilityTheory.monotone_cdf μ (le_of_lt (lt_of_not_ge hyq))
        grind
      linarith
    grind
  · rintro ⟨q, hqa, hqF⟩
    have hq : sInf S ≤ _ := csInf_le (by
        obtain ⟨b, hb⟩ := Filter.eventually_atBot.1 ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu))
        refine ⟨b, ?_⟩
        intro y hy
        grind) hqF
    linarith

/-- The transition quantile restricted to positive starts and uniform levels is measurable in both
arguments. -/
theorem measurable_conditionedTransitionQuantileOn (hν : 0 ≤ ν) (ht : 0 < t) :
    Measurable  fun z : Set.Ioi (0 : ℝ) × Set.Ioo (0 : ℝ) 1 =>
      conditionedTransitionQuantile ν t z.1.1 z.2.1  := by
  apply measurable_of_Iio
  intro a
  let E : ℚ → Set (Set.Ioi (0 : ℝ) × Set.Ioo (0 : ℝ) 1) := fun q =>
    {z | z.2.1 ≤ ProbabilityTheory.cdf
      (conditionedPositiveTransitionMeasure ν t z.1.1) q}
  rw [show (fun z  =>
      conditionedTransitionQuantile ν t z.1.1 z.2.1) ⁻¹' Set.Iio a =
        ⋃ q : {q : ℚ // q < a}, E q.1 by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, E]
      let  :=
        isProbabilityMeasure_conditionedPositiveTransitionMeasure hν ht z.1.2
      exact (cdfGeneralizedQuantile_lt_iff_exists_rat _ _ z.2.2.1 z.2.2.2).trans (by
          simp)]
  apply MeasurableSet.iUnion
  intro q
  have hpair : Measurable  fun z : Set.Ioi _ × Set.Ioo (0 : ℝ) 1 =>
      (z.2.1, ProbabilityTheory.cdf
        (conditionedPositiveTransitionMeasure ν t z.1.1) q.1)  := (measurable_subtype_coe.comp measurable_snd).prodMk
                                                              ((show Measurable  fun x : Set.Ioi (0 : ℝ) => ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x.1) q.1  by
      apply Antitone.measurable
      intro x y hxy
      change ProbabilityTheory.cdf
          _ q.1 ≤
        ProbabilityTheory.cdf _ q.1
      rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht y.property,
        conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht x.property]
      exact conditionedPositiveTransitionDensity_start_cdf_le hν ht x.property hxy).comp measurable_fst)
  measurability

end DOZZ.Proofs

section

open MeasureTheory ProbabilityTheory

open Topology

open scoped Topology

attribute [local instance] Measure.Subtype.measureSpace

namespace DOZZ.Proofs

/-- The positive-state chain started from the entrance quantile at `t₀`. Coordinate zero samples
the entrance law; coordinate `n+1` samples the transition from step `n` to step `n+1`. -/
def conditionedPositiveEntranceQuantileWalkOn
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (u : ℕ → Set.Ioo (0 : ℝ) 1)
    (hν : 0 ≤ ν) (ht₀ : 0 < t₀) (hdt : ∀ n, 0 < dt n) : ℕ → Set.Ioi (0 : ℝ)
  | 0 => ⟨cdfGeneralizedQuantile
      (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t₀)) (u 0).1,
      conditionedPositiveEntranceQuantile_pos hν ht₀ (u 0).2.1 (u 0).2.2⟩
  | n + 1 => ⟨conditionedTransitionQuantile ν (dt n)
      (conditionedPositiveEntranceQuantileWalkOn ν t₀ dt u hν ht₀ hdt n).1
      (u (n + 1)).1,
      conditionedPositiveTransitionQuantile_pos hν (hdt n)
        (conditionedPositiveEntranceQuantileWalkOn ν t₀ dt u hν ht₀ hdt n).2
        (u (n + 1)).2.1 (u (n + 1)).2.2⟩

/-- Every fixed-time coordinate of the entrance quantile walk is measurable in the whole sequence
of independent uniform inputs. -/
theorem measurable_conditionedPositiveEntranceQuantileWalkOn
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (ht₀ : 0 < t₀)
    (hdt : ∀ n, 0 < dt n) (n : ℕ) :
    Measurable  fun u  =>
      conditionedPositiveEntranceQuantileWalkOn ν t₀ dt u hν ht₀ hdt n  := by
  induction n with
  | zero =>
      exact ((show Measurable  fun u : Set.Ioo (0 : ℝ) 1 => cdfGeneralizedQuantile (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t₀)) u.1  by
          let  :=
            isProbabilityMeasure_conditionedPositiveEntranceMeasure hν ht₀
          apply Monotone.measurable
          intro u v huv
          exact cdfGeneralizedQuantile_monoOn_Ioo _ u.2 v.2 huv).comp (measurable_pi_apply 0)).subtype_mk 
  | succ n ih =>
      exact ((measurable_conditionedTransitionQuantileOn hν (hdt n)).comp (ih.prodMk (measurable_pi_apply (n + 1)))).subtype_mk

end DOZZ.Proofs

end

section

open MeasureTheory

open scoped ENNReal

attribute [local instance] Measure.Subtype.measureSpace

namespace DOZZ.Proofs

/-- If each fresh input `u` samples the transition law `K x`, then an independent input pair
`(x,u)` gives the Markov rectangle formula for the graph `(x,f(x,u))`. -/
theorem map_prod_graph_apply_rect
    {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
    (μ : Measure X) (η : Measure U) [SFinite η] (f : X × U → Y) (hf : Measurable f)
    (K : X → Measure Y)
    (hK : ∀ x, η.map (fun u => f (x, u)) = K x)
    (A : Set X) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ.prod η).map (fun z => (z.1, f z)) (A ×ˢ B) =
      ∫⁻ x in A, K x B ∂μ := by
  let F (z : X × U) := (z.1, f z)
  have hF : Measurable F := measurable_fst.prodMk hf
  have hRect  := hA.prod hB
  rw [Measure.map_apply hF hRect, Measure.prod_apply (hRect.preimage hF), ← lintegral_indicator hA]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · have hfx : Measurable  fun u => f (x, u)  :=
      hf.comp (measurable_const.prodMk measurable_id)
    rw [show Prod.mk x ⁻¹'  F ⁻¹'  A ×ˢ B   =
        (fun u => f (x, u)) ⁻¹' B by grind, Set.indicator_of_mem hx, ← Measure.map_apply hfx hB, hK x]
  · have hset : Prod.mk x ⁻¹'  F ⁻¹'  A ×ˢ B   = ∅ := by
      grind
    simp_all

/-- A fresh uniform level in the subtype `(0,1)` samples the explicit transition probability
measure from every positive start. -/
theorem conditionedPositiveTransitionQuantile_map_uniformSubtype
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (x : Set.Ioi 0) :
    (volume : Measure (Set.Ioo (0 : ℝ) 1)).map
      (fun u => conditionedTransitionQuantile ν t x.1 u.1) =
        conditionedPositiveTransitionMeasure ν t x.1 := by
  let μ := conditionedPositiveTransitionMeasure ν t x.1
  let q  :=  cdfGeneralizedQuantile (ProbabilityTheory.cdf μ) 
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_conditionedPositiveTransitionMeasure hν ht x.2
  have hqUniform : AEMeasurable q uniformOpenUnit := aemeasurable_cdfGeneralizedQuantile_Ioo μ 
  have hcoe :
      (volume : Measure (Set.Ioo (0 : ℝ) 1)).map Subtype.val = uniformOpenUnit := by
    rw [MeasurableSet.map_coe_volume measurableSet_Ioo, uniformOpenUnit]
  calc
    _ =
      _ := (AEMeasurable.map_map_of_aemeasurable (by
                                      rw [hcoe]
                                      assumption) measurable_subtype_coe.aemeasurable).symm
    _ = uniformOpenUnit.map q := by grind
    _ = μ :=  by
      grind [cdfGeneralizedQuantile_map_uniformOpenUnit] 

end DOZZ.Proofs

end

namespace DOZZ.Proofs

/-- The absolute supremum on the unit Brownian time window. -/
def brownianUnitNorm (p : BrownianPath) : ℝ :=
  ‖p.restrict (Icc 0 (1 : ℝ≥0))‖

/-- The window norm is continuous on the full path carrier. -/
theorem continuous_brownianUnitNorm : Continuous brownianUnitNorm :=
  continuous_norm.comp (ContinuousMap.continuous_restrict _)

/-- Reflection on both signs bounds the absolute unit-window norm tail by four Gaussian tails. -/
theorem brownianUnitNorm_tail_le {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) {r : ℝ} (hr : 0 < r) :
    P {p | r ≤ brownianUnitNorm p} ≤
      4 * ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) := by
  have hs : {p  | r ≤ brownianUnitNorm p} ⊆
      {p | ∃ t ≤ (1 : ℝ≥0), r ≤ p t} ∪
        {p | ∃ t ≤ (1 : ℝ≥0), r ≤ -p t} := by
    intro p hp
    obtain ⟨t, ht, he⟩ :=  show ∃ t , t ≤ 1 ∧ |p t| = brownianUnitNorm p by
        obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
          (nonempty_Icc.mpr (by norm_num : (0 : ℝ≥0) ≤ 1))
          (continuous_abs.comp p.continuous).continuousOn
        exact ⟨t, ht.2, le_antisymm ((p.restrict _).norm_coe_le_norm ⟨t, ht⟩) ((ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun s => hmax s.2)⟩ 
    change r ≤ _ at hp
    grind
  exact (((measure_mono hs).trans (measure_union_le _ _)).trans_eq (by
     have hn := brownian_runningMaximum_reflection 1 hr hB.neg (by norm_num)
     change P {p | ∃ t ≤ _, r ≤ -p t} = 2 * P {p | r < -p 1} at hn
     rw [brownian_runningMaximum_reflection 1 hr hB (by norm_num), hn])).trans ((add_le_add (mul_le_mul' le_rfl (show P {p | r < p 1} ≤ ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) by
 have hb := brownian_terminal_event_bound (a := -r) (-r ^ 2) 1 {p | r < p 1} hB.toIsPreBrownianReal fun p hp => by change r < _ at hp; nlinarith
 have he : -r ^ 2 + (-r) ^ 2 * (1 : ℝ) / 2 = -r ^ 2 / 2 := by ring
 simp_all))
     (mul_le_mul' le_rfl (show P {p | r < -p 1} ≤ ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) by
 have hb := brownian_terminal_event_bound _ 1 {p | r < -p 1} hB.neg.toIsPreBrownianReal fun p hp => by
    change r < _ at hp
    change -r *  -p 1  ≤ -r ^ 2
    nlinarith
 have he : -r ^ 2 + (-r) ^ 2 * (1 : ℝ) / 2 = -r ^ 2 / 2 := by ring
 simp_all))).trans_eq (by ring))

variable {Ω : Type*} [MeasurableSpace Ω] (θ x : ℝ) {ν : ℝ} (n : ℕ) (γ : ℝ) {P : Measure Ω}
  (μ : Measure ℝ) (F : ℕ → Ω → ℝ≥0∞) (q : ℝ) {B : Ω → BrownianPath × BrownianPath} {t : ℝ}
  {Z : Ω → Measure ℝ}

/-- A nonnegative real variable can be bounded by its integer lower-level exponential sum. -/
theorem ennreal_exp_le_integer_levels (hx : 0 ≤ x) (hθ : 0 ≤ θ) :
    ENNReal.ofReal (Real.exp (θ * x)) ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (θ * ((n : ℝ) + 1))) *
         {y : ℝ | (n : ℝ) ≤ y}.indicator (fun _ => 1) x  := by
  let n  := Nat.floor x
  have hn : (n : ℝ) ≤ x := Nat.floor_le hx
  have hn' : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hn'.le hθ))).trans (Eq.trans_le (by simp_all) (ENNReal.le_tsum  n))

/-- The quadratic Gaussian tail wins over every exponential weight. -/
theorem summable_brownianWindow_exponential_series :
    Summable  fun n : ℕ => Real.exp (θ * (n + 1) - n ^ 2 / 2)  := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (θ + 1))
  rw [← summable_nat_add_iff N]
  apply (Real.summable_exp_neg_nat.mul_left (Real.exp θ)).of_nonneg_of_le
    fun _ => (Real.exp_pos _).le
  intro n
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hx : 0 ≤ ((n + N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnN : N ≤ ((n + N : ℕ) : ℝ) := by simp
  have hm := mul_le_mul_of_nonneg_right (hN.trans hnN) hx
  grind

/-- The deterministic series constant for a unit-window exponential moment. -/
def brownianWindowExponentialConstant (θ : ℝ) : ℝ≥0∞ :=
  4 * ∑' n : ℕ, ENNReal.ofReal
    (Real.exp (θ * ((n : ℝ) + 1) - (n : ℝ) ^ 2 / 2))

/-- A deterministic restart preserves the full continuous Brownian path law. -/
theorem brownianPath_deterministic_shift_map {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) (s : ℝ≥0) :
    P.map (brownianShiftPath s) = P := by
  apply brownianPath_measure_eq_of_process_map_eq
  have hm : Measurable (brownianShiftPath s) :=
    continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_map
    (Measurable.of_eval ContinuousMap.measurable_eval) hm]
  exact brownian_shift_process_map_eq s hB.toIsPreBrownianReal ContinuousMap.measurable_eval

/-- The joined value of a pair of continuous entrance paths at a signed time. -/
def reflectionPairValue (b : BrownianPath × BrownianPath) (s : ℝ) : ℝ :=
  if hs : 0 ≤ s then b.1 ⟨s, hs⟩ else b.2 ⟨-s, by linarith⟩

/-- The exponential integrand as a jointly measurable function of a path pair and signed time. -/
def reflectionMassInputIntegrand (γ : ℝ)
    (z : (BrownianPath × BrownianPath) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ * reflectionPairValue z.1 z.2))

/-- The contribution of one finite shell to the reflection mass input. -/
def reflectionMassInputShell (γ : ℝ) (n : ℕ)
    (z : (BrownianPath × BrownianPath) × Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ s, reflectionMassInputIntegrand γ (z.1, s) ∂
    (finiteRestrictionOnSet (translationShell n) z.2 : Measure ℝ)

/-- Summing the shell contributions gives a measurable extension to arbitrary path-measure pairs. -/
def reflectionMassInputShellSum (γ : ℝ)
    (z : (BrownianPath × BrownianPath) × Measure ℝ) : ℝ≥0∞ :=
  ∑' n, reflectionMassInputShell γ n z

/-- If the lateral measure is locally finite almost surely, the reflection mass input is
almost-everywhere measurable under its joint path-measure law. -/
theorem aemeasurable_reflectionMassInput_map_of_locallyFinite {pair : Ω → (BrownianPath × BrownianPath) × Measure ℝ} (hpair : AEMeasurable pair P) (hlocal : ∀ᵐ ω ∂P, LocallyFiniteOnTranslationWindows (pair ω).2) :
    AEMeasurable (twoSidedReflectionMassInput γ) (P.map pair) := by
  have hlocalMap : ∀ᵐ z ∂P.map pair, LocallyFiniteOnTranslationWindows z.2 := by
    have hp : MeasurableSet {z : (BrownianPath × BrownianPath) × _ |
        LocallyFiniteOnTranslationWindows z.2} :=
      measurableSet_locallyFiniteOnTranslationWindows.preimage measurable_snd
    grind [ae_map_iff]
  exact (Measurable.tsum (by
      intro n
      have hInt := measurable_lintegral_finiteMeasure_parameter
        (f := reflectionMassInputIntegrand γ) (by
          have hval : Measurable  fun z : (BrownianPath × BrownianPath) × ℝ =>
              reflectionPairValue z.1 z.2  := by
            change Measurable (Function.uncurry reflectionPairValue)
            classical
            have heval : Measurable  fun z :  ℝ≥0 × BrownianPath  => z.2 z.1  :=
              by fun_prop
            let pos (z : (BrownianPath × BrownianPath) × ℝ) := z.1.1 ⟨max z.2 0, le_max_right ..⟩
            let neg (z : (BrownianPath × BrownianPath) × ℝ) := z.1.2 ⟨max (-z.2) 0, le_max_right ..⟩
            have hpos : Measurable pos := by
              dsimp [pos]
              exact heval.comp  (by fun_prop : Measurable fun z : (BrownianPath × BrownianPath) × ℝ =>
                ((⟨max z.2 0, le_max_right ..⟩ : ℝ≥0), z.1.1)) 
            have hneg : Measurable neg := by
              dsimp [neg]
              exact heval.comp  (by fun_prop : Measurable fun z : (BrownianPath × BrownianPath) × ℝ =>
                ((⟨max .., le_max_right ..⟩ : ℝ≥0), z.1.2)) 
            convert  Measurable.ite (measurableSet_le measurable_const measurable_snd)
                 hpos hneg  using 1
            funext z
            change (if hs : 0 ≤ z.2 then z.1.1 _ else
                z.1.2 _) =
               if 0 ≤ z.2 then _ else _ 
            grind
          change Measurable fun z : _ =>
           ENNReal.ofReal _
          fun_prop)
      have hrest : Measurable  fun z : (BrownianPath × BrownianPath) × _ =>
          finiteRestrictionOnSet _ z.2  :=
        (measurable_finiteRestrictionOnSet (measurableSet_translationShell n)).comp
          measurable_snd
      have hpair  :=
        measurable_fst.prodMk hrest
      exact hInt.comp hpair)).aemeasurable.congr (show twoSidedReflectionMassInput γ =ᵐ[P.map pair]
      reflectionMassInputShellSum γ by
      filter_upwards [hlocalMap] with z hz
      let f (s : ℝ) := reflectionMassInputIntegrand γ (z.1, s)
      have hfinite n  := lt_of_le_of_lt (measure_mono (translationShell_subset_window n)) (hz n)
      have hshellMeasure n :
          finiteRestrictionOnSet (translationShell n) z.2 =
            ⟨z.2.restrict _,
              (MeasureTheory.isFiniteMeasure_restrict).2 (ne_of_lt (hfinite n))⟩ := by
        grind [finiteRestrictionOnSet]
      have hdecomp : Measure.sum (fun n => z.2.restrict (translationShell n)) = z.2 := by
        rw [← Measure.restrict_iUnion translationShell_pairwise_disjoint
          measurableSet_translationShell, translationShell_iUnion,
          Measure.restrict_univ]
      calc
         ∫⁻ s, f s ∂z.2  = ∑' n, ∫⁻ s, f s ∂z.2.restrict (translationShell n) := Eq.trans (by grind) (lintegral_sum_measure f _)
        _ = _ := by
          apply tsum_congr
          intro n
          rw [reflectionMassInputShell, hshellMeasure n]
          rfl).symm

/-- Nonpositive powers reverse mass inequalities, including at zero and infinity. -/
theorem ennreal_rpow_antitone_nonpos {x y : ℝ≥0∞} (hxy : x ≤ y) (hq : q ≤ 0) : y ^ q ≤ x ^ q := by
  simpa only [← ENNReal.rpow_neg, neg_neg] using  ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hxy (neg_nonneg.mpr hq))

variable (hB : AEMeasurable B P) (hq : 1 ≤ q) (hZ : IsLateralGMCOf P γ Z)

include hB hZ

/-- Local finiteness makes the actual full reflection mass AE measurable for any AE measurable
path pair; a conditioned law is not needed for this carrier fact. -/
theorem twoSidedReflectionMass_aemeasurable_of_lateral :
    AEMeasurable (fun ω => twoSidedReflectionMass γ B Z ω) P := by
  have hp  := hB.prodMk hZ.2.2.2.1
  exact (aemeasurable_reflectionMassInput_map_of_locallyFinite γ hp (by
  filter_upwards [hZ.2.2.2.2.1] with ω hω
  intro n
  bound)).comp_aemeasurable hp

/-- Every real moment integrand of the actual reflection mass is AE measurable. -/
theorem twoSidedReflectionMass_rpow_aemeasurable_of_lateral :
    AEMeasurable (fun ω =>  twoSidedReflectionMass γ B Z ω  ^ q) P := ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
                                                                  (twoSidedReflectionMass_aemeasurable_of_lateral γ hB hZ)

/-- A finite strictly positive moment implies almost sure finite reflection mass. -/
theorem twoSidedReflectionMass_finite_ae_of_positive_moment (hq : 0 < q) (hm :  ∫⁻ ω,  twoSidedReflectionMass γ B Z ω  ^ q ∂P  < ⊤) :
    ∀ᵐ ω ∂P, twoSidedReflectionMass γ B Z ω < ⊤ := by
  filter_upwards [ ae_lt_top' (twoSidedReflectionMass_rpow_aemeasurable_of_lateral γ q hB hZ) hm.ne ] with ω hω
  apply lt_top_iff_ne_top.mpr
  intro hz
  simp_all

omit hB hZ

/-- The two conditioned-process clauses already imply AE measurability of the whole path pair. -/
theorem conditionedPair_aemeasurable (hB : IsTwoSidedConditionedBrownianProcess P B ν) : AEMeasurable B P :=
  hB.1.1.prodMk hB.2.1.1

/-- A positive unit-block exponential envelope on the continuous path carrier. -/
def positiveBlockEnvelope (γ : ℝ) (n : ℝ≥0) (p : BrownianPath) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ * p n + |γ| * brownianUnitNorm (brownianShiftPath n p)))

/-- The envelope is measurable as a function of the actual full path. -/
theorem measurable_positiveBlockEnvelope (n : ℝ≥0) :
    Measurable (positiveBlockEnvelope γ n) := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                                          ((measurable_const.mul (ContinuousMap.measurable_eval n)).add
                                            (measurable_const.mul (continuous_brownianUnitNorm.measurable.comp (continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id))))))

/-- A block of the positive half-cylinder for an arbitrary continuous radial path and measure. -/
def positiveLateralBlock (γ : ℝ) (n : ℝ≥0)
    (p : BrownianPath) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (n : ℝ) ((n : ℝ) + 1),
    ENNReal.ofReal (Real.exp (γ * p (Real.toNNReal s))) ∂μ

/-- Independent radial and lateral inputs factor the arbitrary given-chaos block estimate. -/
theorem positiveLateralBlock_moment_le_independent_envelope (hγ : 0 ≤ γ) (hq : 0 ≤ q) (n : ℝ≥0) {B : Ω → BrownianPath} (hB : AEMeasurable B P) (hZ : AEMeasurable Z P) (hi : IndepFun B Z P) :
     ∫⁻ ω,  positiveLateralBlock γ n (B ω) (Z ω)  ^ q ∂P  ≤
      (∫⁻ ω, positiveBlockEnvelope (q * γ) n (B ω) ∂P) *
         ∫⁻ ω,  Z ω (Ioc n (n + 1))  ^ q ∂P  := by
  let f  := positiveBlockEnvelope (q * γ) n
  let g (μ : Measure ℝ) := μ (Ioc (n : ℝ) ((n : ℝ) + 1))  ^ q
  have hf : Measurable f := measurable_positiveBlockEnvelope ..
  have hg : Measurable g := ENNReal.continuous_rpow_const.measurable.comp
    (Measure.measurable_coe measurableSet_Ioc)
  have he := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hf.comp_aemeasurable hB) (hg.comp_aemeasurable hZ) (hi.comp hf hg)
  change  ∫⁻ ω, f _ * g _ ∂P  =
    (∫⁻ ω, f _ ∂P) *  ∫⁻ ω, g _ ∂P  at he
  rw [← he]
  apply lintegral_mono
  intro ω
  have hb := ENNReal.rpow_le_rpow (show positiveLateralBlock .. ≤ positiveBlockEnvelope .. * (Z ω) (Ioc n (n + 1)) by
      rw [← setLIntegral_const]
      apply setLIntegral_mono' measurableSet_Ioc
      intro s hs
      let t : ℝ≥0 := ⟨s - n, sub_nonneg.mpr hs.1.le⟩
      have ht : t ∈ Icc 0 (1 : ℝ≥0) := ⟨bot_le, by exact_mod_cast (by
        change s - _ ≤ 1
        grind)⟩
      have he : Real.toNNReal s = n + t := by
        apply NNReal.eq_iff.mpr
        rw [Real.coe_toNNReal s (n.coe_nonneg.trans hs.1.le), NNReal.coe_add]
        change s = _ + (s - _)
        ring
      have hn := ((brownianShiftPath n (B ω)).restrict _).norm_coe_le_norm ⟨t, ht⟩
      change |(B ω) _ - _| ≤ brownianUnitNorm _ at hn
      have hex : (B ω) (Real.toNNReal s) ≤ (B ω) n + brownianUnitNorm (brownianShiftPath n (B ω)) := by
        grind
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [abs_of_nonneg hγ]
      nlinarith) hq
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq,
    show  positiveBlockEnvelope ..  ^ q = positiveBlockEnvelope (q * γ) n (B ω) by
      grind [positiveBlockEnvelope, ennreal_exp_rpow, abs_of_nonneg]] at hb
  assumption

/-- Integrating the exponential radial weight over the positive half-line. -/
def positiveLateralMass (γ : ℝ) (p : BrownianPath) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (γ * p (Real.toNNReal s))) ∂μ

/-- The actual positive half-mass is precisely the sum of its unit blocks. -/
theorem positiveLateralMass_eq_tsum_blocks (p : BrownianPath) :
    positiveLateralMass γ p μ = ∑' n : ℕ, positiveLateralBlock γ n p μ := by
  unfold positiveLateralMass positiveLateralBlock
  rw [← show  ⋃ n : ℕ, Ioc (n : ℝ) ((n : ℝ) + 1)  = Ioi _ by
      ext s
      constructor
      · intro hs
        obtain ⟨n, hn⟩ := mem_iUnion.mp hs
        grind
      · intro hs
        let n  := Nat.ceil s - 1
        have he : (n : ℝ) + 1 = (Nat.ceil s : ℝ) := by exact_mod_cast  Nat.sub_add_cancel (Nat.one_le_ceil_iff.mpr hs) 
        apply mem_iUnion.mpr
        grind [Nat.ceil_lt_add_one, Nat.le_ceil]]
  exact lintegral_iUnion (fun _ => measurableSet_Ioc)
    (by
      intro m n hmn
      apply disjoint_left.mpr
      intro x hm hn
      rcases lt_or_gt_of_ne hmn with h | h
      · have he : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.add_one_le_iff.mpr h
        grind
      · have he : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.add_one_le_iff.mpr h
        grind) _

include hq

theorem lintegral_finset_rpow_root_le_sum (hF : ∀ n, AEMeasurable (F n) P) (S : Finset ℕ) :
    (∫⁻ ω, (∑ n ∈ S, F n ω) ^ q ∂P) ^ (1 / q) ≤
      ∑ n ∈ S, (∫⁻ ω,  F n ω  ^ q ∂P) ^ (1 / q) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, lintegral_zero,
      ENNReal.zero_rpow_of_pos (by positivity),
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hq))]
    positivity
  | @insert n S hn ih =>
    have hs : AEMeasurable (fun ω => ∑ i ∈ S, F i ω) P :=
      by
        fun_prop
    have hb := ENNReal.lintegral_Lp_add_le (hF n) hs hq
    change (∫⁻ ω, (_ + _) ^ q ∂P) ^ _ ≤
      _ at hb
    simp only [Finset.sum_insert hn]
    exact hb.trans (add_le_add le_rfl ih)

/-- Infinite Minkowski assembly for nonnegative block masses, using their actual root moments. -/
theorem lintegral_tsum_rpow_le_root_moments_power (hF : ∀ n, AEMeasurable (F n) P) :  ∫⁻ ω, (∑' n, F n ω) ^ q ∂P  ≤
      (∑' n, (∫⁻ ω,  F n ω  ^ q ∂P) ^ (1 / q)) ^ q := by
  have hqp  := lt_of_lt_of_le zero_lt_one hq
  have hmono ω : Monotone (fun N  => (∑ n ∈ Finset.range N, F n ω) ^ q) := by
    intro N M hNM
    apply ENNReal.rpow_le_rpow _ hqp.le
    gcongr
  exact le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (fun N =>
              ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
                (by
                  fun_prop))
               (ae_of_all _ hmono) (ae_of_all _ fun ω => ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
                                                  (ENNReal.tendsto_nat_tsum _))) (by
      intro N
      have he := ENNReal.rpow_le_rpow ((lintegral_finset_rpow_root_le_sum F q hq hF (Finset.range N)).trans
                               (ENNReal.sum_le_tsum _)) hqp.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hqp.ne', ENNReal.rpow_one] at he
      assumption)

end DOZZ.Proofs
