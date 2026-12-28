module

public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import Mathlib.MeasureTheory.Function.Floor
import DOZZ.Brownian.ConditionedFutureKernelMarkov
import Mathlib.MeasureTheory.Constructions.Pi
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DOZZ.Brownian.ConditionedKernelShiftedRatio
public import DOZZ.Brownian.Barrier.KilledEndpoint

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology BigOperators CompactlySupported

namespace DOZZ.Proofs

/-- A countable measurable selector partitions every nonnegative integral into its disjoint fibers. -/
theorem brownian_lintegral_selector_fibers {E : Type*} [MeasurableSpace E] (μ : Measure E) {A : Set E} (hA : MeasurableSet A) {κ : E → ℕ} (hκ : Measurable κ) (F : E → ℝ≥0∞) :
     ∫⁻ z in A, F z ∂μ  = ∑' j, ∫⁻ z in A ∩ {z | κ z = j}, F z ∂μ := by
  have hm j : MeasurableSet (A ∩ {z | _ = j}) := hA.inter (measurableSet_eq_fun hκ measurable_const)
  conv_lhs => rw [show A = ⋃ j , A ∩ {z | κ z = j} by
      ext z
      simp]
  exact lintegral_iUnion hm (by
      intro i j hij
      grind) F

/-- The actual observation tuple at fixed absolute times, together with its first-hit lifetime. -/
def brownianOrderedFirstHitObservation (a c : ℝ) (n : ℕ) (ts : Fin n → ℝ≥0)
    (p : BrownianPath) : (Fin n → ℝ) × ℝ :=
  ((fun i => c-(p (ts i)+a*(ts i : ℝ))), (firstPassageTime (driftedBrownianPath a p) c : ℝ))

variable {P : Measure BrownianPath} (a : ℝ) (m : ℕ) (c : ℝ) (ha : 0 < a) (n : ℕ) (hc : 0 < c)
  {κ : ℝ → ℕ} (ss : Fin (n+1) → ℝ≥0) {b : ℝ≥0} (t : ℝ) (hss : StrictMono ss) (hκ : Measurable κ)
  (hs0 : 0 < ss 0) (hb : ss (Fin.last n) < b) (ts : ℕ → Fin n → ℝ≥0)
  {H : ((Fin (n+1) → ℝ) × ℝ) → ℝ≥0∞} (hH : Measurable H)

/-- Every fixed absolute-time observation map is measurable on the actual path carrier. -/
theorem measurable_brownianOrderedFirstHitObservation (ts : Fin n → ℝ≥0) :
    Measurable (brownianOrderedFirstHitObservation a c n ts) := (show Measurable _ by
                                                              apply measurable_pi_iff.mpr
                                                              intro i
                                                              exact measurable_const.sub ((ContinuousMap.measurable_eval _).add measurable_const)).prodMk (NNReal.continuous_coe.measurable.comp ((measurable_firstPassageTime c).comp
                                                                              (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))))

include ha hc in
/-- A finite ordered marked law restricted to any lifetime cell beyond its last observation has exactly the corresponding restriction of its full density. -/
theorem brownianPath_firstHit_ordered_cell_map (hB : IsBrownianReal (fun t p => p t) P) {ts : Fin (n+1) → ℝ≥0} (ht0 : ∀ i, 0 < ts i) (hts : StrictMono ts) {S : Set ℝ} (hS : MeasurableSet S) (hafter : ∀ t ∈ S, (ts (Fin.last n)) < t) :
    (P.restrict {p  | (firstPassageTime (driftedBrownianPath a p) c : ℝ) ∈ S}).map
      (brownianOrderedFirstHitObservation a c (n+1) ts) =
      ((volume.prod volume).withDensity (fun z  =>
        brownianFirstHitFinitePDF a (n+1) (brownianFirstHitElapsed (n+1) ts) c z.1 z.2)).restrict {z | z.2 ∈ S} := by
  have he : (P.restrict {p  | ts (Fin.last n) < firstPassageTime (driftedBrownianPath a p) c}).map (fun p => ( fun i => c-(p (ts i)+a*(ts i : ℝ)) , (firstPassageTime (driftedBrownianPath a p) c : ℝ))) = (volume.prod volume).withDensity  fun z : (Fin (n+1) → ℝ) × ℝ => brownianFirstHitFinitePDF a (n+1) (brownianFirstHitElapsed (n+1) ts) c z.1 z.2  := by
      have he := brownianPath_firstHit_finite_density_map a _ c _ hB ha hc (brownianFirstHitElapsed_pos _ ts ht0 hts)
      rw [brownianFirstHitHorizon_elapsed n hts.monotone] at he
      have hs : brownianFirstHitSamples _ (brownianFirstHitElapsed (n+1) ts) a c =
           fun p  => fun i => c-(p (ts i)+a* ts i )  := by
        funext p i
        simp [brownianFirstHitSamples, brownianFirstHitTimes_elapsed n hts.monotone]
      simp_all
  change (P.restrict _).map
    (brownianOrderedFirstHitObservation a c _ ts) = _ at he
  rw [← he,Measure.restrict_map (measurable_brownianOrderedFirstHitObservation ..) (by measurability), Measure.restrict_restrict_of_subset (by
      intro p hp
      tauto)]
  rfl

/-- A measurable lifetime selector chooses a finite observation tuple from a countable family. -/
def brownianSelectedFirstHitObservation (a c : ℝ) (n : ℕ)
    (κ : ℝ → ℕ) (ts : ℕ → Fin n → ℝ≥0) (p : BrownianPath) : (Fin n → ℝ) × ℝ :=
  brownianOrderedFirstHitObservation a c n (ts (κ (firstPassageTime (driftedBrownianPath a p) c : ℝ))) p

include hκ

/-- The complete actual observation map selected by its lifetime is measurable. -/
theorem measurable_brownianSelectedFirstHitObservation :
    Measurable (brownianSelectedFirstHitObservation a c n κ ts) := by
  have hm : Measurable  fun z : ℕ × BrownianPath => brownianOrderedFirstHitObservation a c n (ts z.1) z.2  :=
    measurable_from_prod_countable_right  fun j => measurable_brownianOrderedFirstHitObservation a c n (ts j) 
  exact hm.comp ((hκ.comp (NNReal.continuous_coe.measurable.comp ((measurable_firstPassageTime c).comp
                             (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))))).prodMk measurable_id)

/-- The countably selected complete finite density is a measurable function of states and absolute lifetime. -/
theorem measurable_brownianSelectedFirstHitPDF :
    Measurable  fun z : (Fin n → ℝ) × ℝ =>
      brownianFirstHitFinitePDF a n (brownianFirstHitElapsed n (ts (κ z.2))) c z.1 z.2  := by
  have hm : Measurable  fun z : ℕ ×  _ × ℝ  =>
      brownianFirstHitFinitePDF a n (brownianFirstHitElapsed n (ts z.1)) c z.2.1 z.2.2  :=
    measurable_from_prod_countable_right  fun j =>
      measurable_brownianFirstHitFinitePDF_fixed a n c (brownianFirstHitElapsed n (ts j)) 
  exact hm.comp ((hκ.comp measurable_snd).prodMk measurable_id)

include ha hc hH in
/-- Countably selected deterministic observation tuples have their exact selected density law whenever every selected observation precedes the actual lifetime cell. -/
theorem brownianPath_firstHit_selected_lintegral (hB : IsBrownianReal (fun t p => p t) P) {ts : ℕ → Fin (n+1) → ℝ≥0} (ht0 : ∀ j i, 0 < ts j i) (hts : ∀ j, StrictMono (ts j)) {A : Set ℝ} (hA : MeasurableSet A) (hafter : ∀ t ∈ A, (ts (κ t) (Fin.last n)) < t) :
    (∫⁻ p in {p  | (firstPassageTime (driftedBrownianPath a p) c : ℝ) ∈ A},
      H (brownianSelectedFirstHitObservation a c (n+1) κ ts p) ∂P) =
      ∫⁻ z  in {z | z.2 ∈ A},
        brownianFirstHitFinitePDF a (n+1) (brownianFirstHitElapsed (n+1) (ts (κ z.2))) c z.1 z.2*H z ∂volume.prod volume := by
  have hmτ : Measurable  fun p : BrownianPath => (firstPassageTime (driftedBrownianPath a p) c : ℝ)  :=
    NNReal.continuous_coe.measurable.comp ((measurable_firstPassageTime c).comp
      (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)))
  rw [brownian_lintegral_selector_fibers (A := {p  | (firstPassageTime .. : ℝ) ∈ A}) (κ :=  fun p => κ _ ) P (hA.preimage hmτ) (hκ.comp hmτ),
    brownian_lintegral_selector_fibers (A := {z  | z.2 ∈ A}) (κ := fun z => κ z.2) (volume.prod volume) (hA.preimage measurable_snd) (hκ.comp measurable_snd)]
  apply tsum_congr
  intro j
  let S  := A ∩ {t | κ t = j}
  have hS : MeasurableSet S := hA.inter (by measurability)
  exact Eq.trans (by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (hS.preimage hmτ)] with p hp
          dsimp [brownianSelectedFirstHitObservation]
          grind) ((show  ∫⁻ p in {p : BrownianPath | (firstPassageTime _ c : ℝ) ∈ S}, H _ ∂P  = ∫⁻ z : (Fin _ → ℝ) × ℝ in {z | z.2 ∈ S}, brownianFirstHitFinitePDF a _ _ c z.1 z.2*H z ∂volume.prod volume from ((lintegral_map hH (measurable_brownianOrderedFirstHitObservation a c _ ( ts j  : Fin (n+1) → ℝ≥0))).symm.trans (by rw [brownianPath_firstHit_ordered_cell_map (P := P) (ts := ( ts j  : Fin (n+1) → ℝ≥0)) (S := S) a c ha n hc hB (ht0 j) (hts j) hS (by grind)])).trans (by
                     rw [restrict_withDensity (by measurability),
                       lintegral_withDensity_eq_lintegral_mul _
                         (measurable_brownianFirstHitFinitePDF_fixed ..) hH]
                     rfl)).trans (by
     apply lintegral_congr_ae
     filter_upwards [ae_restrict_mem (hS.preimage measurable_snd)] with z hz
     grind))

omit hκ

/-- A dyadic lifetime-cell index, defined measurably on the whole real time axis. -/
def brownianLifetimeCellIndex (m : ℕ) (t : ℝ) : ℕ :=
  Nat.ceil (Real.toNNReal t*brownianDyadicMesh m)

/-- The dyadic lifetime ceiling, without any stopping-time assertion. -/
def brownianLifetimeCeiling (m : ℕ) (t : ℝ) : ℝ≥0 :=
  (brownianLifetimeCellIndex m t : ℝ≥0)/brownianDyadicMesh m

/-- The dyadic lifetime index is a measurable countable selector. -/
theorem measurable_brownianLifetimeCellIndex : Measurable (brownianLifetimeCellIndex m) := Nat.measurable_ceil.comp (measurable_real_toNNReal.mul_const _)

/-- The dyadic lifetime ceiling is at least its nonnegative input time. -/
theorem brownianLifetimeCeiling_lower :
    Real.toNNReal t ≤ brownianLifetimeCeiling m t := by
  have hq : 0 < brownianDyadicMesh m := pow_pos (by positivity) m
  apply (le_div_iff₀ hq).mpr
  exact_mod_cast Nat.le_ceil _

/-- The lifetime ceiling differs from its input by at most one dyadic mesh interval. -/
theorem brownianLifetimeCeiling_upper :
    brownianLifetimeCeiling m t ≤ Real.toNNReal t+(brownianDyadicMesh m)⁻¹ := by
  have hq : 0 < brownianDyadicMesh m := pow_pos (by positivity) m
  apply (div_le_iff₀ hq).mpr
  have hc :  Nat.ceil (_*brownianDyadicMesh m)  ≤ _*brownianDyadicMesh m+1 := LE.le.trans (by exact_mod_cast Nat.ceil_le_floor_add_one (Real.toNNReal t*brownianDyadicMesh m)) (add_le_add (Nat.floor_le zero_le) le_rfl)
  rw [add_mul,inv_mul_cancel₀ hq.ne']
  assumption

/-- Dyadic mesh widths tend to zero. -/
theorem tendsto_brownianLifetimeMesh_zero :
    Tendsto (fun m  => (brownianDyadicMesh m)⁻¹) atTop (𝓝 0) := by
  rw [show (fun m  => (brownianDyadicMesh m)⁻¹) = fun m => (1/2)^m by
      simp [brownianDyadicMesh]]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- A countable grid horizon is clipped above the localization cutoff. -/
def brownianLifetimeGridHorizon (b : ℝ≥0) (m j : ℕ) : ℝ≥0 :=
  max b ((j : ℝ≥0)/brownianDyadicMesh m)

/-- On a lifetime above the cutoff, its selected clipped grid horizon is exactly its ceiling. -/
theorem brownianLifetimeGridHorizon_selected (hbt : b < t) :
    brownianLifetimeGridHorizon b m (brownianLifetimeCellIndex m t) = brownianLifetimeCeiling m t := by
  apply max_eq_right
  exact (NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal t (le_of_lt ((NNReal.coe_nonneg b).trans_lt hbt))];linarith)).trans (brownianLifetimeCeiling_lower ..)

/-- The deterministic forward observation times attached to a reversed-time tuple in a lifetime cell. -/
def brownianReversalGridTimes (n : ℕ) (ss : Fin (n+1) → ℝ≥0) (b : ℝ≥0) (m j : ℕ) : Fin (n+1) → ℝ≥0 :=
  fun i => brownianLifetimeGridHorizon b m j-ss i.rev

include ha hc hH hss hb in
/-- The exact dyadic lifetime-cell approximation law follows from countable selection of the actual deterministic finite densities. -/
theorem brownianPath_firstHit_reversal_grid_lintegral (hB : IsBrownianReal (fun t p => p t) P) (hmesh : (brownianDyadicMesh m)⁻¹ < ss 0) :
    (∫⁻ p in {p : BrownianPath | (b : ℝ) < (firstPassageTime (driftedBrownianPath a p) c : ℝ)},
      H (brownianSelectedFirstHitObservation a c (n+1) (brownianLifetimeCellIndex m)
        (brownianReversalGridTimes n ss b m) p) ∂P) =
      ∫⁻ z : (Fin (n+1) → ℝ) × ℝ in {z | (b : ℝ) < z.2},
        brownianFirstHitFinitePDF a (n+1)
          (brownianFirstHitElapsed (n+1) (brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m z.2)))
          c z.1 z.2*H z ∂volume.prod volume :=
  brownianPath_firstHit_selected_lintegral a c ha n hc (measurable_brownianLifetimeCellIndex m) hH hB (by
      intro j i
      apply tsub_pos_iff_lt.mpr
      exact ((hss.monotone (Fin.le_last i.rev)).trans_lt hb).trans_le (le_max_left _ _)) (by
      intro j
      intro i k hik
      exact tsub_lt_tsub_left_of_le (((hss.monotone (Fin.le_last i.rev)).trans hb.le).trans (le_max_left _ _)) (hss (Fin.rev_lt_rev.mpr hik))) measurableSet_Ioi (by
      intro t hbt
      have hs0 : _ ≤ brownianLifetimeGridHorizon b m (brownianLifetimeCellIndex m t) :=
        ((hss.monotone (Fin.zero_le _)).trans hb.le).trans (le_max_left _ _)
      have ht  := (NNReal.coe_nonneg b).trans (Set.mem_Ioi.1 hbt).le
      have hceil :  brownianLifetimeCeiling m t  ≤ t+ (brownianDyadicMesh m)⁻¹  := by
        have he := NNReal.coe_le_coe.mpr (brownianLifetimeCeiling_upper m t)
        simp_all
      have hδ  := NNReal.coe_lt_coe.mpr hmesh
      change ((brownianLifetimeGridHorizon b m _-ss _ : ℝ≥0) : ℝ) < t
      rw [Fin.rev_last,NNReal.coe_sub hs0,brownianLifetimeGridHorizon_selected m t hbt]
      linarith)

/-- Every selected deterministic forward grid time converges to its lifetime-indexed forward time. -/
theorem tendsto_brownianReversalGridTimes_selected (n : ℕ) (ss : Fin (n+1) → ℝ≥0)
    (b : ℝ≥0) (t : ℝ) (hbt : b < t) (i : Fin (n+1)) :
    Tendsto (fun m => brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m t) i)
      atTop (𝓝 (Real.toNNReal t-ss i.rev)) := by
  rw [show (fun m => brownianReversalGridTimes ..) =
      fun m => brownianLifetimeCeiling m t-ss i.rev by
      grind [brownianReversalGridTimes, brownianLifetimeGridHorizon_selected]]
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using tendsto_const_nhds.add tendsto_brownianLifetimeMesh_zero)
     (fun m => brownianLifetimeCeiling_lower ..) fun m => brownianLifetimeCeiling_upper ..).sub tendsto_const_nhds

theorem killed_eq_positiveParts (T : ℝ≥0) (x y : ℝ) :
    brownianKilledTransitionPDF a T x y =
      Real.exp (a*(y-x)-a^2*T/2)*
        (gaussianPDFReal 0 T (max y 0-max x 0)-gaussianPDFReal 0 T (max y 0+max x 0)) := by
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · simp_all [brownianKilledTransitionPDF, max_eq_left hx.le, max_eq_left hy.le]
    simp_all [brownianKilledTransitionPDF, gaussianPDFReal]
  simp_all [brownianKilledTransitionPDF]

theorem finiteDensity_continuousAt {ds : Fin n → ℝ≥0} (xs : Fin n → ℝ) (hds : ∀ i, 0 < ds i) (ht : (brownianFirstHitHorizon n ds : ℝ) < t) :
    ContinuousAt (fun z : (Fin n → ℝ≥0) × (ℝ × ((Fin n → ℝ) × ℝ)) =>
      (brownianFirstHitFinitePDF a n z.1 z.2.1 z.2.2.1 z.2.2.2).toReal) (ds,(c,(xs,t))) := by
  induction n generalizing c t with
  | zero =>
    change ContinuousAt (fun z : (Fin 0 → ℝ≥0) × (ℝ × ((Fin 0 → ℝ) × ℝ)) =>
      (ENNReal.ofReal (brownianFirstHitDensity a z.2.1 z.2.2.2)).toReal) _
    simp_rw [ENNReal.toReal_ofReal']
    exact ((continuousAt_brownianFirstHitDensity_joint a c ht).comp_of_eq
      (continuous_snd.fst.prodMk continuous_snd.snd.snd).continuousAt rfl).max continuousAt_const
  | succ n ih =>
    have hd : Continuous (fun z : (Fin (n+1) → ℝ≥0) × (ℝ × ((Fin (n+1) → ℝ) × ℝ)) => z.1 0) := by fun_prop
    have hx : Continuous (fun z : (Fin (n+1) → ℝ≥0) × (ℝ × ((Fin (n+1) → ℝ) × ℝ)) => z.2.2.1 0) := by fun_prop
    have hk := (show ContinuousAt (fun z : ℝ≥0 × (ℝ × ℝ) => brownianKilledTransitionPDF (-a) z.1 z.2.1 z.2.2) ((ds 0),(c,(xs 0))) by
        have hT := (ne_of_gt (hds 0))
        simp_rw [killed_eq_positiveParts]
        have h1 : ContinuousAt (fun z : ℝ≥0 × (ℝ × ℝ) =>
            gaussianPDFReal 0 z.1 (max z.2.2 0-max z.2.1 0)) ((ds 0),(c,(xs 0))) :=
          (continuousAt_brownian_heatPDF (max (xs 0) 0-max c 0) hT).comp_of_eq
      
            (continuous_fst.prodMk ((continuous_snd.snd.max continuous_const).sub
              (continuous_snd.fst.max continuous_const))).continuousAt rfl
        have h2 : ContinuousAt (fun z : ℝ≥0 × (ℝ × ℝ) =>
            gaussianPDFReal 0 z.1 (max z.2.2 0+max z.2.1 0)) ((ds 0),(c,(xs 0))) :=
          (continuousAt_brownian_heatPDF (max (xs 0) 0+max c 0) hT).comp_of_eq
      
            (continuous_fst.prodMk ((continuous_snd.snd.max continuous_const).add
              (continuous_snd.fst.max continuous_const))).continuousAt rfl
        fun_prop).comp_of_eq (x := (ds,(c,(xs,t))))
      (hd.prodMk (continuous_snd.fst.prodMk hx)).continuousAt rfl
    have hr := (ih (xs 0) (t-(ds 0 : ℝ)) (ds := Fin.tail ds) (Fin.tail xs) (fun i => hds i.succ) (by
        change ((ds 0+brownianFirstHitHorizon n (Fin.tail ds) : ℝ≥0) : ℝ) < t at ht
        rw [NNReal.coe_add] at ht
        linarith)).comp_of_eq (x := (ds,(c,(xs,t))))
      (((show Continuous (Fin.tail : (Fin (n+1) → ℝ≥0) → Fin n → ℝ≥0) by fun_prop).comp continuous_fst).prodMk
        (hx.prodMk (((show Continuous (Fin.tail : (Fin (n+1) → ℝ) → Fin n → ℝ) by fun_prop).comp continuous_snd.snd.fst).prodMk
          (continuous_snd.snd.snd.sub (NNReal.continuous_coe.comp hd))))).continuousAt rfl
    simp_rw [brownianFirstHitFinitePDF,ENNReal.toReal_mul,ENNReal.toReal_ofReal']
    fun_prop

/-- The complete finite density is jointly measurable in every elapsed time, starting level, state and absolute lifetime. -/
theorem measurable_brownianFirstHitFinitePDF_all :
    Measurable  fun z : (Fin n → ℝ≥0) ×  ℝ ×  (Fin n → ℝ) × ℝ   =>
      brownianFirstHitFinitePDF a n z.1 z.2.1 z.2.2.1 z.2.2.2  := by
  induction n with
  | zero =>
      exact (measurable_brownianFirstHitDensity_joint.comp
        (measurable_const.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))).ennreal_ofReal
  | succ n ih =>
      have hd : Measurable  fun z : (Fin (n+1) → ℝ≥0) ×  ℝ ×  (Fin (n+1) → ℝ) × ℝ   => z.1 0  :=
        (measurable_pi_apply 0).comp measurable_fst
      have hx : Measurable  fun z : (Fin (n+1) → ℝ≥0) ×  ℝ ×  (Fin (n+1) → ℝ) × ℝ   => z.2.2.1 0  :=
        (measurable_pi_apply 0).comp (by fun_prop)
      exact ((show Measurable  fun z  => brownianKilledTransitionPDF (-a) z.1 z.2.1 z.2.2  by
          classical
          exact Measurable.ite (by measurability)
            (by fun_prop) measurable_const).comp
        (hd.prodMk ((measurable_fst.comp measurable_snd).prodMk hx))).ennreal_ofReal.mul
        (ih.comp (((show Continuous Fin.tail by fun_prop).measurable.comp measurable_fst).prodMk (hx.prodMk (((show Continuous Fin.tail by fun_prop).measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk ((measurable_snd.comp (measurable_snd.comp measurable_snd)).sub (NNReal.continuous_coe.measurable.comp hd))))))

theorem elapsed_continuous :
    Continuous (brownianFirstHitElapsed n) := by
  cases n with
  | zero =>
    fun_prop
  | succ n =>
    apply continuous_pi
    intro i
    exact Fin.cases (continuous_apply 0) (fun j => ((continuous_apply j.succ).sub (continuous_apply j.castSucc))) i

theorem reversal_times_pos (n : ℕ) (ss : Fin (n+1) → ℝ≥0)
    (hss : StrictMono ss) (v : ℝ≥0) (hv : ss (Fin.last n) < v) (i : Fin (n+1)) :
    0 < v-ss i.rev :=
  tsub_pos_iff_lt.mpr ((hss.monotone (Fin.le_last i.rev)).trans_lt hv)

include hss in
theorem reversal_times_strictMono {v : ℝ≥0} (hv : ss (Fin.last n) < v) :
    StrictMono  fun i : Fin (n+1) => v-ss i.rev  := fun i j hij => tsub_lt_tsub_left_of_le ((hss.monotone (Fin.le_last i.rev)).trans hv.le)
                                                               (hss (Fin.rev_lt_rev.mpr hij))

/-- The source reversal density, in forward coordinate order, with its absolute lifetime retained. -/
def brownianFirstHitReversedPDF (a c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (z : (Fin (n+1) → ℝ) × ℝ) : ℝ≥0∞ :=
  brownianFirstHitFinitePDF a (n+1)
    (brownianFirstHitElapsed (n+1) (fun i => Real.toNNReal z.2-ss i.rev)) c z.1 z.2

theorem measurable_brownianFirstHitReversedPDF :
    Measurable (brownianFirstHitReversedPDF a c n ss) := by
  have htimes : Measurable  fun z : (Fin (n+1) → ℝ) × ℝ => fun i : Fin (n+1) =>
      Real.toNNReal z.2-ss i.rev  := by
    fun_prop
  exact (measurable_brownianFirstHitFinitePDF_all ..).comp
    
    (((elapsed_continuous _).measurable.comp htimes).prodMk (measurable_const.prodMk measurable_id))

include hss hb hs0

theorem tendsto_gridPDF {z : (Fin (n+1) → ℝ) × ℝ} (hz : b < z.2) :
    Tendsto (fun m => brownianFirstHitFinitePDF a (n+1)
      (brownianFirstHitElapsed (n+1)
        (brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m z.2))) c z.1 z.2)
      atTop (𝓝 (brownianFirstHitReversedPDF a c n ss z)) := by
  let ts (i : Fin (n+1)) := Real.toNNReal z.2-ss i.rev
  have ht : ss (Fin.last n) < Real.toNNReal z.2 := by
    apply hb.trans
    apply NNReal.coe_lt_coe.mp
    simp_all
  have hts  := reversal_times_strictMono n ss hss ht
  simpa only [Function.comp_def, ENNReal.ofReal_toReal (brownianFirstHitFinitePDF_ne_top a _ c _), brownianFirstHitReversedPDF] using  ENNReal.continuous_ofReal.tendsto _ |>.comp ((finiteDensity_continuousAt a c _ z.2 z.1 (brownianFirstHitElapsed_pos _ ts (reversal_times_pos n ss hss _ ht) hts) (by
                                                                              rw [brownianFirstHitHorizon_elapsed n hts.monotone, Fin.rev_last,NNReal.coe_sub ((hss.monotone (Fin.zero_le _)).trans ht.le),
                                                                                Real.coe_toNNReal z.2 ((NNReal.coe_nonneg b).trans hz.le)]
                                                                              simp_all)).tendsto.comp ((((elapsed_continuous _).tendsto _).comp (tendsto_pi_nhds.mpr (tendsto_brownianReversalGridTimes_selected n ss b z.2 hz))).prodMk_nhds tendsto_const_nhds))

theorem gridPDF_compact_bound {K : Set ((Fin (n+1) → ℝ) × ℝ)} (hK : IsCompact K) :
    ∃ C , 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ z ∈ K, b < z.2 →
      (brownianFirstHitFinitePDF a (n+1)
        (brownianFirstHitElapsed (n+1)
          (brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m z.2))) c z.1 z.2).toReal ≤ C := by
  let ε  := ss 0/2
  have hε : 0 < ε := by positivity
  let D  := Icc 0 ε ×ˢ (K ∩ {z | b ≤ z.2})
  let F (w : ℝ≥0 ×  (Fin (n+1) → ℝ) × ℝ) := (brownianFirstHitFinitePDF a (n+1)
                                              (brownianFirstHitElapsed (n+1) fun i =>  Real.toNNReal w.2.2+w.1 -ss i.rev) c w.2.1 w.2.2).toReal
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (hK.inter_right (isClosed_le continuous_const continuous_snd))).bddAbove_image (fun w hw => (show ContinuousAt (fun w : ℝ≥0 ×  (Fin (n+1) → ℝ) × ℝ  => (brownianFirstHitFinitePDF a (n+1) (brownianFirstHitElapsed (n+1)  fun i =>  Real.toNNReal w.2.2+w.1 -ss i.rev ) c w.2.1 w.2.2).toReal) _ by
      let v  := Real.toNNReal w.2.2+w.1
      let ts (i : Fin _) := v-ss i.rev
      have hz0  := (NNReal.coe_nonneg b).trans (hw.2.2 : (b : ℝ) ≤ w.2.2)
      have ht : ss (Fin.last n) < v := by
        apply hb.trans_le
        exact (show b ≤ Real.toNNReal w.2.2 by
            grind [NNReal.coe_le_coe.mp, Real.coe_toNNReal]).trans  le_self_add 
      have hts  := reversal_times_strictMono n ss hss ht
      exact ContinuousAt.comp' (g := fun d : (Fin _ → ℝ≥0) ×  ℝ ×  (Fin _ → ℝ) × ℝ   =>
          (brownianFirstHitFinitePDF a _ d.1 d.2.1 d.2.2.1 d.2.2.2).toReal) (f := fun w : ℝ≥0 ×  (Fin _ → ℝ) × ℝ  =>
          (brownianFirstHitElapsed _ _,
            (c,(w.2.1,w.2.2))))
        (finiteDensity_continuousAt a c _ w.2.2 w.2.1 (brownianFirstHitElapsed_pos _ ts (reversal_times_pos n ss hss v ht) hts) (by
          rw [brownianFirstHitHorizon_elapsed n hts.monotone]
          change ((v-ss (Fin.last n).rev : ℝ≥0) : ℝ) < w.2.2
          rw [Fin.rev_last,NNReal.coe_sub ((hss.monotone (Fin.zero_le _)).trans ht.le)]
          have hv : (v : ℝ) = w.2.2+(w.1 : ℝ) := by
            simp [v, Real.coe_toNNReal w.2.2 hz0]
          have hrr := NNReal.coe_lt_coe.mpr ( hw.1.2.trans_lt (by bound)  : w.1 < ss 0)
          linarith))
        (((elapsed_continuous _).comp (by fun_prop)).prodMk
     (by fun_prop)).continuousAt).continuousWithinAt : ContinuousOn F D)
  refine ⟨max C 0,by positivity,?_⟩
  filter_upwards [tendsto_brownianLifetimeMesh_zero.eventually (gt_mem_nhds hε)] with m hm
  intro z hz hzt
  let r  := brownianLifetimeCeiling m z.2-Real.toNNReal z.2
  have hw : (r,z) ∈ D := ⟨⟨zero_le,by
      apply (tsub_le_iff_right).mpr
      exact (brownianLifetimeCeiling_upper m z.2).trans (by grind)⟩,hz,hzt.le⟩
  rw [← show F (r,z) = (brownianFirstHitFinitePDF a _
      _ c z.1 z.2).toReal by
      dsimp [F]
      rw [add_tsub_cancel_of_le (brownianLifetimeCeiling_lower m z.2)]
      congr 3
      grind [brownianReversalGridTimes, brownianLifetimeGridHorizon_selected]]
  exact (hC (mem_image_of_mem F hw)).trans (by simp)

omit hss hb hs0

/-- The actual lifetime-indexed observations in the forward coordinate order used by the cell law. -/
def brownianFirstHitReversedObservation (a c : ℝ) (n : ℕ)
    (ss : Fin (n+1) → ℝ≥0) (p : BrownianPath) : (Fin (n+1) → ℝ) × ℝ :=
  ((fun i => c-(p (firstPassageTime (driftedBrownianPath a p) c-ss i.rev)+
    a*((firstPassageTime (driftedBrownianPath a p) c-ss i.rev : ℝ≥0) : ℝ))),
    (firstPassageTime (driftedBrownianPath a p) c : ℝ))

theorem measurable_reversedObservation :
    Measurable (brownianFirstHitReversedObservation a c n ss) := by
  have hτ : Measurable  fun p : BrownianPath => firstPassageTime (driftedBrownianPath a p) c  :=
    (measurable_firstPassageTime c).comp (continuous_brownianDriftPath.comp (continuous_const.prodMk continuous_id)).measurable
  exact (show Measurable  _  by
      apply measurable_pi_iff.mpr
      intro i
      have ht := hτ.sub (measurable_const (a := ss i.rev))
      exact measurable_const.sub (((continuous_eval.measurable).comp (measurable_id.prodMk ht)).add
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp ht)))).prodMk (NNReal.continuous_coe.measurable.comp hτ)

include ha hc hss hb hs0

/-- Actual random-lifetime reversed samples have the killed/hitting density obtained from the source ceiling-cell calculation. -/
theorem brownianPath_firstHit_reversed_observation_density_map_localized (hB : IsBrownianReal (fun t p => p t) P) :
    (P.restrict {p  | b < (firstPassageTime (driftedBrownianPath a p) c : ℝ)}).map
      (brownianFirstHitReversedObservation a c n ss) =
      ((volume.prod volume).restrict {z  | (b : ℝ) < z.2}).withDensity
        (brownianFirstHitReversedPDF a c n ss) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have := isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top
    (by
      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
      let μ : Measure ((Fin (n+1) → ℝ) × ℝ) :=
        (volume.prod volume).restrict {z | b < z.2}
      let F (m : ℕ) (z : (Fin (n+1) → ℝ) × ℝ) := brownianFirstHitFinitePDF a (n+1)
                                                   (brownianFirstHitElapsed (n+1)
                                                     (brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m z.2))) c z.1 z.2
      have hF m  :=
        measurable_brownianSelectedFirstHitPDF (κ := brownianLifetimeCellIndex m) a c _ (measurable_brownianLifetimeCellIndex m) (brownianReversalGridTimes n ss b m)
      exact ((lintegral_congr_ae ((show ∀ᵐ z ∂μ, Tendsto _ atTop _ by
     filter_upwards [ae_restrict_mem (by measurability)] with z hz
     apply tendsto_gridPDF <;> assumption).mono fun _ h => h.liminf_eq.symm)).trans_le ((lintegral_liminf_le hF).trans_eq (show Tendsto _ atTop
     _ by
     apply tendsto_const_nhds.congr'
     filter_upwards [tendsto_brownianLifetimeMesh_zero.eventually (gt_mem_nhds hs0)] with m hm
     simpa using (brownianPath_firstHit_reversal_grid_lintegral (P := P) (b := b) (H := fun _ => 1) a m c ha n hc ss hss hb measurable_const hB hm)).liminf_eq)).trans prob_le_one))
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  have he : (∫⁻ p in {p  | (b : ℝ) < (firstPassageTime (driftedBrownianPath a p) c : ℝ)}, (f (brownianFirstHitReversedObservation a c n ss p) : ℝ≥0∞) ∂P) = ∫⁻ z  in {z | (b : ℝ) < z.2}, brownianFirstHitReversedPDF a c n ss z*(f z : ℝ≥0∞) ∂volume.prod volume := by
      classical
      let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
      let A  := {p | (b : ℝ) < (firstPassageTime (driftedBrownianPath a p) c : ℝ)}
      let μ : Measure ((Fin (n+1) → ℝ) × ℝ) :=
        (volume.prod volume).restrict {z | (b : ℝ) < z.2}
      let G : ℕ → BrownianPath → (Fin _ → ℝ) × ℝ := fun m =>
        brownianSelectedFirstHitObservation a c _ (brownianLifetimeCellIndex m) (brownianReversalGridTimes n ss b m)
      let F (m : ℕ) (z : (Fin _ → ℝ) × ℝ) := brownianFirstHitFinitePDF a _
                                                   (brownianFirstHitElapsed (n+1)
                                                     (brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m z.2))) c z.1 z.2
      have hG m : Measurable _ := measurable_brownianSelectedFirstHitObservation (κ := brownianLifetimeCellIndex m) a c _ (measurable_brownianLifetimeCellIndex m) (brownianReversalGridTimes n ss b m)
      have hF m : Measurable _ := measurable_brownianSelectedFirstHitPDF (κ := brownianLifetimeCellIndex m) a c _ (measurable_brownianLifetimeCellIndex m) (brownianReversalGridTimes n ss b m)
      have hH : Continuous _ := ENNReal.continuous_coe.comp f.continuous
      obtain ⟨M,hM⟩ := (f.hasCompactSupport.isCompact_range f.continuous).bddAbove
      have hMz (z) : _ ≤ M := hM (mem_range_self z)
      have hleft : Tendsto (fun m => ∫⁻ p in A, (f (G m p)) ∂P) atTop
          (𝓝 (∫⁻ p in A, (f (brownianFirstHitReversedObservation a c n ss p)) ∂P)) := by
        apply tendsto_lintegral_of_dominated_convergence fun _ => M
        · fun_prop
        · intro m
          exact ae_of_all _ fun p => ENNReal.coe_le_coe.mpr (hMz (G m p))
        · rw [lintegral_const]
          exact ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)
        · filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const
               (NNReal.continuous_coe.measurable.comp ((measurable_firstPassageTime c).comp
                 (continuous_brownianDriftPath.comp (continuous_const.prodMk continuous_id)).measurable)))] with p hp
          exact (hH.tendsto _).comp (by
              let τ := firstPassageTime (driftedBrownianPath a p) c
              have ht i : Tendsto
                  (fun m => brownianReversalGridTimes n ss b m (brownianLifetimeCellIndex m τ) i)
                    atTop (𝓝 (τ-ss i.rev)) := by
                simpa using tendsto_brownianReversalGridTimes_selected n ss b τ hp i
              rw [nhds_prod_eq]
              exact (show Tendsto _ atTop
                  _ by
                  apply tendsto_pi_nhds.mpr
                  intro i
                  exact (tendsto_const_nhds ).sub (((p.continuous.tendsto _).comp (ht i)).add ((tendsto_const_nhds ).mul ((NNReal.continuous_coe.tendsto _).comp (ht i))))).prodMk (tendsto_const_nhds ))
      obtain ⟨C,hC,hbound⟩ := gridPDF_compact_bound (b := b) (K := tsupport f) a c n ss hss hs0 hb f.hasCompactSupport
      let B  :=
        (tsupport f).indicator fun _ => ENNReal.ofReal C*M
      have hfin : ∫⁻ z, B z ∂μ ≠ ∞ := by
        rw [lintegral_indicator f.hasCompactSupport.measurableSet,setLIntegral_const]
        apply ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
        exact ne_top_of_le_ne_top f.hasCompactSupport.measure_lt_top.ne (Measure.restrict_apply_le _ _)
      have hμA : MeasurableSet {z : (Fin (n+1) → ℝ) × ℝ | (b : ℝ) < z.2} :=
        measurableSet_lt measurable_const measurable_snd
      apply tendsto_nhds_unique hleft
      apply (show Tendsto (fun m => ∫⁻ z, F m z*(f z : ℝ≥0∞) ∂μ) atTop
          _ by
          apply tendsto_lintegral_filter_of_dominated_convergence B
          · exact Eventually.of_forall fun m => (hF m).mul hH.measurable
          · filter_upwards [hbound] with m hm
            filter_upwards [ae_restrict_mem hμA] with z hz
            by_cases hk : z ∈ tsupport f
            · rw [show B z = ENNReal.ofReal C*(M : ℝ≥0∞) from Set.indicator_of_mem hk _]
              exact mul_le_mul' (by
                  grind [brownianFirstHitFinitePDF_ne_top, ENNReal.ofReal_toReal, ENNReal.ofReal_le_ofReal]) (ENNReal.coe_le_coe.mpr (hMz z))
            simp [image_eq_zero_of_notMem_tsupport hk]
          · assumption
          · filter_upwards [ae_restrict_mem hμA] with z hz
            grind [ENNReal.Tendsto.mul_const, tendsto_gridPDF, ENNReal.coe_ne_top]).congr'
      filter_upwards [tendsto_brownianLifetimeMesh_zero.eventually (gt_mem_nhds hs0)] with m hm
      exact (brownianPath_firstHit_reversal_grid_lintegral (P := P) (b := b) (H := fun z => (f z)) a m c ha n hc ss hss hb hH.measurable hB hm).symm
  have hH : Measurable  fun z => (f z : ℝ≥0∞)  := (ENNReal.continuous_coe.comp f.continuous).measurable
  rw [← lintegral_map hH
      (measurable_reversedObservation ..)] at he
  have hden := lintegral_withDensity_eq_lintegral_mul
    ((volume.prod volume).restrict {z : (Fin (n+1) → ℝ) × ℝ | b < z.2})
    (measurable_brownianFirstHitReversedPDF a c n ss) hH
  simp at hden
  rw [← hden] at he
  have hl : Integrable (fun z => (f z : ℝ))
      ((P.restrict {p  | (b : ℝ) < (firstPassageTime (driftedBrownianPath a p) c : ℝ)}).map
        (brownianFirstHitReversedObservation a c n ss)) :=
    (NNReal.continuous_coe.comp f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left f.hasCompactSupport  rfl )
  have hr : Integrable (fun z => (f z : ℝ))
      (((volume.prod volume).restrict {z  | (b : ℝ) < z.2}).withDensity
        (brownianFirstHitReversedPDF a c n ss)) :=
    (NNReal.continuous_coe.comp f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left f.hasCompactSupport  rfl )
  rw [lintegral_coe_eq_integral _ hl,lintegral_coe_eq_integral _ hr] at he
  exact (ENNReal.ofReal_eq_ofReal_iff
    (by positivity) (by positivity)).mp he

omit hb

/-- Exhausting the lifetime cutoffs gives the exact reversed observation/lifetime density on its full source domain. -/
theorem brownianPath_firstHit_reversed_observation_density_map (hB : IsBrownianReal (fun t p => p t) P) :
    (P.restrict {p  | ss (Fin.last n) < firstPassageTime (driftedBrownianPath a p) c}).map
      (brownianFirstHitReversedObservation a c n ss) =
      ((volume.prod volume).restrict {z  | (ss (Fin.last n) : ℝ) < z.2}).withDensity
        (brownianFirstHitReversedPDF a c n ss) := by
  let b (m : ℕ) := ss (Fin.last n)+(brownianDyadicMesh m)⁻¹
  let A : ℝ≥0 → Set ((Fin (n+1) → ℝ) × ℝ) := fun u => {z | u < z.2}
  have hb m : ss (Fin.last n) < b m := by
    apply lt_add_of_pos_right
    apply inv_pos.mpr
    unfold brownianDyadicMesh
    positivity
  have hobs := measurable_reversedObservation a c n ss
  have he : (P.map (brownianFirstHitReversedObservation a c n ss)).restrict (A (ss (Fin.last n))) =
      ((volume.prod volume).withDensity (brownianFirstHitReversedPDF a c n ss)).restrict (A (ss (Fin.last n))) := by
    rw [← show  ⋃ m, A _  = A _ by
        ext z
        constructor
        · intro hz
          obtain ⟨m,hm⟩ := mem_iUnion.mp hz
          exact (NNReal.coe_lt_coe.mpr (hb m)).trans hm
        · intro hz
          obtain ⟨m,hm⟩ := ((show Tendsto .. by
              simpa only [b, Function.comp_def, NNReal.coe_add, NNReal.coe_zero, add_zero] using
                (tendsto_const_nhds (x := (ss (Fin.last n) : ℝ))).add ((NNReal.continuous_coe.tendsto 0).comp tendsto_brownianLifetimeMesh_zero)).eventually (Iio_mem_nhds hz)).exists
          exact mem_iUnion.mpr ⟨m,hm⟩,Measure.restrict_iUnion_congr]
    intro m
    rw [Measure.restrict_map hobs (by measurability),restrict_withDensity (by measurability)]
    apply brownianPath_firstHit_reversed_observation_density_map_localized <;> grind
  rw [Measure.restrict_map hobs (by measurability),restrict_withDensity (by measurability)] at he
  assumption

end DOZZ.Proofs
