module

public import DOZZ.Brownian.ConditionedKernelShiftedRatio
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Brownian.Barrier.KilledEndpoint
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Brownian.ConditionedKernelGridComparison
public import DOZZ.Brownian.ConditionedEntranceShift
public import DOZZ.Brownian.ReflectionExponentBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import DOZZ.Brownian.ConditionedEntranceProbability
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Probability.Independence.Integration
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GFFStructure.OffCenterDecomposition
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential
import Mathlib.MeasureTheory.Measure.GiryMonad
public import DOZZ.Statements.Complex.RealUpperTail
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace DOZZ.Proofs

variable (μ : Measure ℝ) {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (γ : ℝ)
  {P : Measure Ω} (a : ℝ) {x : ℝ} (s : ℝ≥0) [IsProbabilityMeasure μ] {M : Ω → Measure ℂ}
  {p : BrownianPath} (b : ℝ) {A : Ω → TwoSidedPath} (T : ℝ≥0) (q : ℝ) {X : BrownianPath → E}
  {Z : Ω → Measure ℝ}

/-- A raw-history evaluation is measurable at every later deterministic horizon. -/
theorem measurable_brownianPath_eval_raw {t : ℝ≥0} (ht : t ≤ s) :
    Measurable[brownianRawFiltration (fun u p => p u)
      (fun u => ContinuousMap.measurable_eval u) s] (fun p : BrownianPath => p t) := Measurable.of_comap_le (le_iSup_of_le t (le_iSup_of_le ht le_rfl))

/-- The entire path stopped at a deterministic time is measurable in the raw past. -/
theorem measurable_stopBrownianPath_raw :
    Measurable[brownianRawFiltration (fun u p => p u)
      (fun u => ContinuousMap.measurable_eval u) s] (fun p  => stopBrownianPath p s) := by
  let := brownianRawFiltration (fun u (p : BrownianPath) => p u) (ContinuousMap.measurable_eval) s
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply measurable_brownianPath_eval_raw <;> grind

/-- A deterministic raw-past observable and the actual full future path have product law. -/
theorem brownianPath_deterministic_restart_joint_map {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) (hX : Measurable[brownianRawFiltration (fun u p => p u)
      (fun u => ContinuousMap.measurable_eval u) s] X) :
    P.map (fun p => (X p,brownianShiftPath s p)) = (P.map X).prod P := by
  apply brownianPath_bounded_restart_joint_map s hB (isStoppingTime_const _ s) fun _ => le_rfl
  rw [IsStoppingTime.measurableSpace_const]
  assumption

/-- Every jointly measurable past/future test integrates against the actual independent future law. -/
theorem brownianPath_deterministic_restart_lintegral {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) (hX : Measurable[brownianRawFiltration (fun u p => p u)
      (fun u => ContinuousMap.measurable_eval u) s] X) {F : E × BrownianPath → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (X p,brownianShiftPath s p) ∂P) =
      ∫⁻ p, ∫⁻ q, F (X p,q) ∂P ∂P := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmX  := hX.mono ((brownianRawFiltration ..).le s) le_rfl
  have hmV : Measurable  fun p : BrownianPath => brownianShiftPath s p  :=
    continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)
  exact ((lintegral_map hF (hmX.prodMk hmV)).symm.trans (by rw [brownianPath_deterministic_restart_joint_map s hB hX])).trans ((lintegral_prod F hF.aemeasurable).trans (lintegral_map (Measurable.lintegral_prod_right  hF) hmX))

/-- The finite-horizon positive-half-line survival event for a path started at a real state. -/
def brownianLowerSurvival (a x : ℝ) (T : ℝ≥0) : Set BrownianPath :=
  {p | ∀ u : ℝ≥0, u ≤ T → 0 ≤ x+p u+a*(u : ℝ)}

/-- Stopping at a horizon preserves its lower survival event pointwise. -/
theorem stopBrownianPath_lowerSurvival :
    stopBrownianPath p T ∈ brownianLowerSurvival a x T ↔ p ∈ brownianLowerSurvival a x T := by
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro hu
  change  0 ≤ x+p _+_  ↔ _
  grind

/-- Lower survival is a measurable event on the continuous-path carrier. -/
theorem measurableSet_brownianLowerSurvival :
    MeasurableSet (brownianLowerSurvival a x T) := by
  rw [show brownianLowerSurvival a x T =
      (fun p  => -p) ⁻¹' {p  | ∀ u : ℝ≥0, u ≤ T → p u+ -a *u ≤ x} by
      ext p
      apply forall_congr'
      intro u
      apply imp_congr_right
      intro hu
      change _ ↔ -p u+_ ≤ x
      grind]
  exact (measurableSet_brownianPath_drift_barrier ..).preimage measurable_neg

/-- Survival is jointly measurable in the initial state and the actual future path. -/
theorem measurableSet_brownianLowerSurvival_joint :
    MeasurableSet {z : ℝ × BrownianPath | z.2 ∈ brownianLowerSurvival a z.1 T} := by
  rw [show {z : ℝ × BrownianPath | z.2 ∈ brownianLowerSurvival a z.1 T} =
      {z |  ⨆ u : Iic T, brownianDriftPath (-a) (-z.2) u  ≤ z.1} by
      ext z
      change (∀ u _, _) ↔
         _  ≤ z.1
      rw [← brownianPath_barrier_iff_runningMaximum]
      apply forall_congr'
      intro u
      apply imp_congr_right
      intro hu
      change _ ↔ -z.2 u+_ ≤ z.1
      grind]
  exact measurableSet_le (((measurable_brownianPath_runningMaximum T).mono ((brownianRawFiltration ..).le T) le_rfl).comp (continuous_brownianDriftPath.measurable.comp (measurable_const.prodMk measurable_snd.neg))) measurable_fst

/-- A surviving past can be tested jointly with the independent full Brownian future. -/
theorem brownianPath_surviving_restart_lintegral {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) {F : ℝ × BrownianPath → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p in brownianLowerSurvival a x s, F (x+p s+a*s,brownianShiftPath s p) ∂P) =
      ∫⁻ p in brownianLowerSurvival a x s, ∫⁻ q, F (x+p s+a*s,q) ∂P ∂P := by
  classical
  let J (z : BrownianPath × BrownianPath) := if z.1 ∈ brownianLowerSurvival a x s then F (x+z.1 s+a*(s : ℝ),z.2) else 0
  have hh := brownianPath_deterministic_restart_lintegral (P := P) (F := J) s hB (measurable_stopBrownianPath_raw s) (Measurable.ite
                                                   ((measurableSet_brownianLowerSurvival (x := x) ..).preimage measurable_fst)
                                                   (by fun_prop)
                                                   measurable_const)
  rw [show (fun p => J _) =
      (brownianLowerSurvival a x s).indicator
         fun p => F (x+p s+a*s,brownianShiftPath s p)  by
      funext p
      simp only [J,Set.indicator_apply,stopBrownianPath_lowerSurvival,show stopBrownianPath p s s = p s by
          change p _ = _
          simp],show (fun p => ∫⁻ q, J _ ∂P) =
      (brownianLowerSurvival a x s).indicator
         fun p => ∫⁻ q, F (x+p s+a*s,q) ∂P  by
      funext p
      by_cases hp : p ∈ brownianLowerSurvival a x s
      · simp only [J,Set.indicator_apply,stopBrownianPath_lowerSurvival,ite_eq_left hp,show stopBrownianPath p s s = p s by
            change p _ = _
            simp]
      simp [J, Set.indicator_apply, stopBrownianPath_lowerSurvival, ite_eq_right hp],lintegral_indicator (measurableSet_brownianLowerSurvival  ..),
    lintegral_indicator (measurableSet_brownianLowerSurvival  ..)] at hh
  assumption

/-- A first hit strictly after a deterministic time is the shifted future first hit plus that time. -/
theorem firstPassageTime_eq_add_shift {c : ℝ} (hh : ∃ u , c ≤ p u) (hs : s < firstPassageTime p c) :
    firstPassageTime p c = s+firstPassageTime (brownianShiftPath s p) (c-p s) := by
  let τ := firstPassageTime p c
  let σ := firstPassageTime (brownianShiftPath s p) (c-p s)
  have hsτ : s ≤ τ := hs.le
  have hσ : σ ≤ τ-s := by
    apply csInf_le  (OrderBot.bddBelow _)
    change _ ≤ _-p s
    rw [add_tsub_cancel_of_le hsτ]
    grind [firstPassageTime_mem]
  have hτ : τ ≤ s+σ := by
    apply csInf_le  (OrderBot.bddBelow _)
    change c ≤ _
    have hm := firstPassageTime_mem (brownianShiftPath ..) (c-p s) (by
        refine ⟨τ-s,?_⟩
        change _ ≤ _-p s
        rw [add_tsub_cancel_of_le hsτ]
        grind [firstPassageTime_mem])
    change _ ≤ p (s+σ)-_ at hm
    linarith
  apply le_antisymm hτ
  have hl : s+σ ≤ s+(τ-s) := by gcongr
  simp_all

/-- Shifting a drifted path adds the same deterministic drift to its shifted Brownian increments. -/
theorem brownianShiftPath_drift :
    brownianShiftPath s (driftedBrownianPath a p) =
      driftedBrownianPath a (brownianShiftPath s p) := by
  ext u
  change  _+_ -(_+_) =
     _-_ +a*_
  push_cast
  ring_nf

/-- The generalized quantile is monotone as a function of the uniform level on `(0,1)`. -/
theorem cdfGeneralizedQuantile_monoOn_Ioo :
    MonotoneOn (fun u => cdfGeneralizedQuantile (ProbabilityTheory.cdf μ) u)
      (Set.Ioo 0 1) := by
  intro u hu v hv huv
  apply csInf_le_csInf
    (by
      obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually
                                                     (isOpen_Iio.mem_nhds hu.1))
      refine ⟨a, ?_⟩
      intro x hx
      grind)
    (by
      obtain ⟨x, hx⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually
                                                     (isOpen_Ioi.mem_nhds hv.2))
      exact ⟨x, (hx x le_rfl).le⟩)
  grind

/-- The generalized CDF inverse is almost everywhere measurable under Lebesgue measure restricted
to `(0,1)`, hence under the standard uniform distribution. -/
theorem aemeasurable_cdfGeneralizedQuantile_Ioo :
    AEMeasurable (fun u => cdfGeneralizedQuantile (ProbabilityTheory.cdf μ) u)
      (volume.restrict (Set.Ioo 0 1)) := aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
                                     (cdfGeneralizedQuantile_monoOn_Ioo μ)

/-- On uniform levels, the generalized inverse lies below `x` exactly when the CDF at `x`
reaches the level. -/
theorem cdfGeneralizedQuantile_le_iff {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile (ProbabilityTheory.cdf μ) u ≤ x ↔
      u ≤ ProbabilityTheory.cdf μ x := by
  let F := ProbabilityTheory.cdf μ
  let S  := {y | u ≤ F y}
  change sInf S ≤ x ↔ u ≤ F x
  constructor
  · intro hqx
    have hseq : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop
        (𝓝[Set.Ici x] x) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by
          have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.add hsmall, Filter.Eventually.of_forall ?_⟩
      intro n
      simp only [Set.mem_Ici]
      exact le_add_of_nonneg_right (by positivity)
    have hFseq : Tendsto (fun n : ℕ => F (x + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (F x)) := by
      convert (F.right_continuous x |>.tendsto).comp hseq using 1
      rfl
    have hvalues (n : ℕ) : u ≤ F (x + 1 / ((n : ℝ) + 1)) := by
      by_contra hnot
      have hbelow : x + 1 / ((n : ℝ) + 1) ≤ sInf S := by
        apply le_csInf (by
            obtain ⟨y, hy⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu1))
            exact ⟨y, le_of_lt (hy y le_rfl)⟩)
        intro y hy
        change u ≤ _ at hy
        by_contra hxy
        have hmono := ProbabilityTheory.monotone_cdf μ (le_of_lt (lt_of_not_ge hxy))
        grind
      have he : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact isClosed_Ici.mem_of_tendsto hFseq (Filter.Eventually.of_forall hvalues)
  · intro hux
    exact csInf_le (by
        obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu))
        refine ⟨a, ?_⟩
        intro y hy
        grind) hux

/-- A uniform random variable on `(0,1)`, using unnormalized Lebesgue restriction (whose total
mass is one). -/
def uniformOpenUnit : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioo 0 1)

instance isProbabilityMeasure_uniformOpenUnit : IsProbabilityMeasure uniformOpenUnit := by
  refine ⟨?_⟩
  simp [uniformOpenUnit, Real.volume_Ioo]

/-- Applying the generalized quantile of a probability law to a uniform level has that law. -/
theorem cdfGeneralizedQuantile_map_uniformOpenUnit :
    (uniformOpenUnit).map (fun u => cdfGeneralizedQuantile
      (ProbabilityTheory.cdf μ) u) = μ := by
  let Q  :=  cdfGeneralizedQuantile (ProbabilityTheory.cdf μ) 
  apply Measure.ext_of_Iic
  intro x
  have hset :  Q ⁻¹' Set.Iic x  ∩ Set.Ioo 0 1 =
      Set.Ioc 0 (ProbabilityTheory.cdf μ x) ∩ Set.Iio 1 := by
    ext u
    constructor
    · intro hu
      have hux  :=
        (cdfGeneralizedQuantile_le_iff μ hu.2.1 hu.2.2).mp hu.1
      grind
    · intro hu
      have hu01 : u ∈ Set.Ioo 0 1 := ⟨hu.1.1, hu.2⟩
      have hq  :=
        (cdfGeneralizedQuantile_le_iff μ hu01.1 hu01.2).mpr hu.1.2
      grind
  calc
    (uniformOpenUnit.map Q) (Set.Iic x) = volume
        (Set.Ioc 0 (ProbabilityTheory.cdf μ x) ∩ Set.Iio 1) := ((Measure.map_apply_of_aemeasurable (by exact aemeasurable_cdfGeneralizedQuantile_Ioo μ) measurableSet_Iic).trans (by rw [uniformOpenUnit, Measure.restrict_apply' measurableSet_Ioo])).trans (by grind)
    _ = μ (Set.Iic x) := Eq.trans (by
          by_cases hF : ProbabilityTheory.cdf μ x < 1
          · rw [Set.inter_eq_left.mpr (by grind), Real.volume_Ioc]
            simp
          · rw [le_antisymm (ProbabilityTheory.cdf_le_one ..) (le_of_not_gt hF)]
            have hset' : Set.Ioc (0 : ℝ) 1 ∩ Set.Iio 1 =
                Set.Ioc 0 1 \ {1} := by
              grind
            simp_all) (ProbabilityTheory.ofReal_cdf μ x)

/-- The plane annulus corresponding to a logarithmic interval, with the origin excluded. -/
def lateralLogAnnulus (a b : ℝ) : Set ℂ :=
  {x | x ≠ 0 ∧ -Real.log ‖x‖ ∈ Ioc a b}

/-- A measurable pathwise bound for the absolute forward radial exponent on a compact window. -/
def lateralWindowBound (γ a b : ℝ) (A : TwoSidedPath) : ℝ :=
  |γ| * ‖A.restrict (Icc a b)‖ + |γ * Q γ| * max |a| |b|

/-- Every compact-window exponent bound is nonnegative. -/
theorem lateralWindowBound_nonneg (A : TwoSidedPath) :
    0 ≤ lateralWindowBound γ a b A := by
  unfold lateralWindowBound
  positivity

/-- The forward weight lies between positive reciprocal bounds on every compact window. -/
theorem lateralForwardWeight_window_bounds (A : TwoSidedPath) (s : ℝ) (hs : s ∈ Icc a b) :
    ENNReal.ofReal (Real.exp (-lateralWindowBound γ a b A)) ≤
        lateralForwardWeight γ A s ∧
      lateralForwardWeight γ A s ≤
        ENNReal.ofReal (Real.exp (lateralWindowBound γ a b A)) := by
  have h := abs_le.mp (show abs (γ * A s - γ * Q γ * |s|) ≤ lateralWindowBound γ a .. by
      have hA  :=
        (A.restrict _).norm_coe_le_norm ⟨s, hs⟩
      have hsabs : |s| ≤ max |a| |b| := by
        grind
      exact (abs_sub ..).trans (Eq.trans_le (by simp) (add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hsabs (abs_nonneg _)))))
  exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h.1),
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h.2)⟩

/-- Reinsertion on an interval is exactly annulus mass; no no-atom hypothesis at zero is needed. -/
theorem lateralProjectedGMC_reinsert_interval (A : TwoSidedPath) (M : Measure ℂ) :
     ∫⁻ s in Ioc a b, lateralForwardWeight γ A s ∂lateralProjectedGMC γ A M  =
      M (lateralLogAnnulus a b) := by
  rw [← lintegral_indicator measurableSet_Ioc, show (Ioc a b).indicator (lateralForwardWeight γ A) =
      fun s => lateralForwardWeight γ A s * (Ioc a b).indicator (fun _ => 1) s by
      funext s
      by_cases hs : s ∈ Ioc a b <;> simp [hs], lateralProjectedGMC_reinsert_lintegral  A M (measurable_const.indicator measurableSet_Ioc), show (fun x  => if x = 0 then (0 : ℝ≥0∞) else
      (Ioc a b).indicator (fun _ => 1) (-Real.log ‖x‖)) =
      (lateralLogAnnulus a b).indicator  fun _ => 1  by
      funext x
      by_cases hx : x = 0
      · have hm : x ∉ lateralLogAnnulus a b := fun h => h.1 hx
        simp_all
      · by_cases hs : -Real.log ‖x‖ ∈ Ioc a b
        · have hm : x ∈ lateralLogAnnulus a b := ⟨hx, hs⟩
          simp_all
        · have hm : x ∉ lateralLogAnnulus a b := fun h => hs h.2
          simp_all, lintegral_indicator (show MeasurableSet (lateralLogAnnulus a b) from (measurableSet_singleton _).compl.inter
                                     (measurableSet_Ioc.preimage
                                       (by fun_prop))),
    setLIntegral_const, one_mul]

/-- Exponentiation of a positive finite exponential factor agrees with the real exponential. -/
theorem ennreal_exp_rpow :
     ENNReal.ofReal (Real.exp x)  ^ q = ENNReal.ofReal (Real.exp (x * q)) := by
  grind [ENNReal.ofReal_rpow_of_pos, Real.exp_pos, Real.exp_mul]

/-- Attenuation used to factor a moment comparison without inverse radial factors. -/
def lateralMomentAttenuation (γ a b q : ℝ) (A : TwoSidedPath) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-|q| * lateralWindowBound γ a b A))

/-- The attenuation is measurable on the full continuous-path carrier. -/
theorem measurable_lateralMomentAttenuation :
    Measurable (lateralMomentAttenuation γ a b q) := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                                                 (measurable_const.mul ((continuous_const.mul
                                                                    (continuous_norm.comp (ContinuousMap.continuous_restrict _))).add continuous_const).measurable))

/-- The comparison factor is strictly positive and at most one on every path. -/
theorem lateralMomentAttenuation_bounds (A : TwoSidedPath) :
    0 < lateralMomentAttenuation γ a b q A ∧
      lateralMomentAttenuation γ a b q A ≤ 1 := ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), le_trans (ENNReal.ofReal_le_ofReal
                                             (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp)
                                                                     (lateralWindowBound_nonneg γ a b A)))) (by simp)⟩

variable (hA : AEMeasurable A P) (hZ : AEMeasurable Z P)

include hA

/-- Under any probability law, the mean attenuation is a strictly positive finite factor. -/
theorem lateralMomentAttenuation_mean_bounds [IsProbabilityMeasure P] :
    0 <  ∫⁻ ω, lateralMomentAttenuation γ a b q (A ω) ∂P  ∧
       ∫⁻ ω, lateralMomentAttenuation γ a b q (A ω) ∂P  ≤ 1 := by
  constructor
  · apply pos_iff_ne_zero.mpr
    intro hz
    obtain ⟨ω, hω⟩ := ((lintegral_eq_zero_iff' ((measurable_lateralMomentAttenuation ..).comp_aemeasurable hA)).mp hz).exists
    exact (ne_of_gt (lateralMomentAttenuation_bounds ..).1) hω
  · exact (lintegral_mono fun ω => (lateralMomentAttenuation_bounds γ a b q (A ω)).2).trans_eq (by simp)

include hZ

/-- At every real moment order, actual independent radial removal gives the factored lower
bound by the corresponding plane-annulus moment. -/
theorem lateral_interval_moment_annular_comparison (hInd : IndepFun A Z P) (hEq : ∀ᵐ ω ∂P, Z ω = lateralProjectedGMC γ (A ω) (M ω)) (hfinite : ∀ᵐ ω ∂P, Z ω (Ioc a b) < ⊤) :
    (∫⁻ ω, lateralMomentAttenuation γ a b q (A ω) ∂P) *
         ∫⁻ ω,  Z ω (Ioc a b)  ^ q ∂P  ≤
      ∫⁻ ω,  M ω (lateralLogAnnulus a b)  ^ q ∂P := by
  let f  := lateralMomentAttenuation γ a b q
  let g (μ : Measure ℝ) := μ (Ioc a b)  ^ q
  have hf  := measurable_lateralMomentAttenuation γ a b q
  have hg : Measurable g := ENNReal.continuous_rpow_const.measurable.comp
    (Measure.measurable_coe measurableSet_Ioc)
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hf.comp_aemeasurable hA) (hg.comp_aemeasurable hZ) (hInd.comp hf hg)
  change  ∫⁻ ω, f _ * g _ ∂P  =
    (∫⁻ ω, f _ ∂P) *  ∫⁻ ω, g _ ∂P  at hprod
  rw [← hprod]
  apply lintegral_mono_ae
  filter_upwards [hEq, hfinite] with ω he hfω
  have hb : ENNReal.ofReal (Real.exp (-lateralWindowBound γ a b (A ω))) * lateralProjectedGMC γ (A ω) (M ω) (Ioc a b) ≤ (M ω) (lateralLogAnnulus a b) ∧ (M ω) (lateralLogAnnulus a b) ≤ ENNReal.ofReal (Real.exp (lateralWindowBound γ a b (A ω))) * lateralProjectedGMC γ (A ω) (M ω) (Ioc a b) := by
      rw [← lateralProjectedGMC_reinsert_interval]
      constructor
      · rw [← setLIntegral_const]
        apply setLIntegral_mono' measurableSet_Ioc
        intro s hs
        exact (lateralForwardWeight_window_bounds γ a b _ s ⟨hs.1.le, hs.2⟩).1
      · rw [← setLIntegral_const]
        apply setLIntegral_mono' measurableSet_Ioc
        intro s hs
        exact (lateralForwardWeight_window_bounds γ a b _ s ⟨hs.1.le, hs.2⟩).2
  rw [← he] at hb
  show ENNReal.ofReal _ *  (Z ω) _  ^ q ≤  (M ω) _  ^ q
  by_cases hq : 0 ≤ q
  · have h := ENNReal.rpow_le_rpow hb.1 hq
    rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hfω.ne,
      ennreal_exp_rpow] at h
    rw [abs_of_nonneg hq]
    grind
  · have hq' : 0 ≤ -q := by linarith
    have h := ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hb.2 hq')
    grind [ENNReal.rpow_neg, neg_neg, ENNReal.mul_rpow_of_ne_top, ENNReal.ofReal_ne_top, hfω.ne, ennreal_exp_rpow]

omit hA

/-- A finite plane-annulus moment transfers to the given lateral interval at the same order,
including inverse orders. No positive or negative moment assumption is hidden in the source
predicate. -/
theorem sourceLateral_interval_moment_finite_of_annular {X : Ω → Distr} (hS : IsSourceLateralProjection P X γ M Z) (hMoment :  ∫⁻ ω,  M ω (lateralLogAnnulus a b)  ^ q ∂P  < ⊤) :
     ∫⁻ ω,  Z ω (Ioc a b)  ^ q ∂P  < ⊤ := by
  let _ := hS.1.1
  obtain ⟨A, hA, hi, he⟩ :=  show ∃ A , AEMeasurable A P ∧ IndepFun A Z P ∧  ∀ᵐ ω ∂P, Z ω = lateralProjectedGMC γ (A ω) (M ω)  by
      obtain ⟨_, _, A, _, hA, _, _, _, _, _, hInd, he⟩ := hS
      exact ⟨A, hA, hInd.congr (by simp) (he.mono fun _ h => h.symm), he⟩ 
  exact ENNReal.lt_top_of_mul_ne_top_right (lt_of_le_of_lt (lateral_interval_moment_annular_comparison γ a b q hA hZ hi he (by
                                                     filter_upwards [he] with ω hω
                                                     rw [hω]
                                                     let _ := hS.2.1.1 ω
                                                     exact lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self)
                                                       (lateralProjectedGMC_Icc_ne_top ..))) hMoment).ne (lateralMomentAttenuation_mean_bounds γ a b q hA).1.ne'

omit hZ

/-- The logarithmic annulus is literally a radial norm annulus. In particular its inner
boundary stays away from zero, as required for local GMC moment estimates. -/
theorem mem_lateralLogAnnulus_iff (x : ℂ) :
    x ∈ lateralLogAnnulus a b ↔ Real.exp (-b) ≤ ‖x‖ ∧ ‖x‖ < Real.exp (-a) := by
  constructor
  · rintro ⟨hx, hleft, hright⟩
    have hn  := norm_pos_iff.mpr hx
    constructor
    · rw [← Real.exp_log hn]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [← Real.exp_log hn]
      exact Real.exp_lt_exp.mpr (by linarith)
  · rintro ⟨hleft, hright⟩
    have hn  := (Real.exp_pos _).trans_le hleft
    refine ⟨norm_ne_zero_iff.mp hn.ne', ?_, ?_⟩
    · have hlog := Real.log_lt_log hn hright
      grind [Real.log_exp]
    · have hlog := Real.log_le_log (Real.exp_pos _) hleft
      grind [Real.log_exp]

/-- The source annulus lies in a fixed ball, independently of the radial witness. -/
theorem lateralLogAnnulus_subset_ball :
    lateralLogAnnulus a b ⊆ Metric.ball 0 (Real.exp (-a)) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact ((mem_lateralLogAnnulus_iff ..).mp hx).2

end DOZZ.Proofs

section

open MeasureTheory ProbabilityTheory Filter Topology Set

open scoped ENNReal NNReal Topology

namespace DOZZ.Proofs

/-- Scalar concentric covariance written in plane coordinates. -/
def originRadialCovariance (s : ℝ) (w : ℂ) : ℝ :=
  min s (-Real.log ‖w‖) + max 0 (-s) + max 0 (Real.log ‖w‖)

/-- The plane potential of one origin circle is precisely the radial covariance. -/
theorem origin_circleKernelPotential_eq (s : ℝ) (w : ℂ) (hw : w ≠ 0) :
     ∫ v, gffKernel w v ∂circleMeasure 0 s  = originRadialCovariance s w := by
  rw [integral_gffKernel_circleMeasure, integral_log_normPlus_circleMeasure_origin_eq_max,
    zero_sub, norm_neg, neg_log_max_exp_eq_min (norm_pos_iff.mpr hw)]
  unfold originRadialCovariance
  grind [normPlus, Real.log_nonneg, Real.log_nonpos]

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The actual radial/circle covariance has the same scalar plane kernel. -/
theorem origin_circle_radial_covariance (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (s : ℝ) (w : ℂ) :
    covariance (fun ω => Xc ω 0 s)
      (fun ω => Xc ω 0 (-Real.log ‖w‖)) P = originRadialCovariance s w := by
  rw [ fun x y r => circleAverage_covariance_integral x y hX r hc ,
    integral_integral_gffKernel_origin]
  simp [originRadialCovariance]

end

/-- The equator pin terms are the positive parts of the logarithmic radius. -/
theorem log_normPlus_eq_max_log {w : ℂ} (hw : w ≠ 0) :
    Real.log (normPlus w) = max 0 (Real.log ‖w‖) := by
  unfold normPlus
  rcases le_total 1 ‖w‖ with hn | hn
  · grind [Real.log_nonneg]
  · rw [max_eq_left hn, Real.log_one, max_eq_left (Real.log_nonpos (by positivity) hn)]

/-- Subtracting the radial covariance cancels the two equator pin terms pointwise. -/
theorem origin_lateralKernel_cancellation {w v : ℂ} (hw : w ≠ 0) (hv : v ≠ 0) :
    gffKernel w v - originRadialCovariance (-Real.log ‖w‖) v =
      -Real.log ‖w - v‖ + Real.log (max ‖w‖ ‖v‖) := by
  rw [show originRadialCovariance .. = -Real.log (max ‖w‖ ‖v‖) + Real.log _ + Real.log (normPlus v) by
      rw [originRadialCovariance, neg_neg,
        min_neg_log_eq_neg_log_max (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hv),
        log_normPlus_eq_max_log hw, log_normPlus_eq_max_log hv], gffKernel]
  ring

/-- The lateral kernel is a logarithm of the scale-free separation. -/
theorem origin_lateralKernel_normalized {w v : ℂ}
    (hw : w ≠ 0) (hv : v ≠ 0) (hsep : w ≠ v) :
    gffKernel w v - originRadialCovariance (-Real.log ‖w‖) v =
      Real.log (max ‖w‖ ‖v‖ / ‖w - v‖) := by
  rw [origin_lateralKernel_cancellation hw hv,
    Real.log_div (by positivity)
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsep))]
  ring

/-- The scale-free separation is unchanged by any nonzero common complex dilation. -/
theorem origin_lateral_normalized_separation_dilation
    (c w v : ℂ) (hc : c ≠ 0) :
    max ‖c * w‖ ‖c * v‖ / ‖c * w - c * v‖ = max ‖w‖ ‖v‖ / ‖w - v‖ := by
  rw [← mul_sub, norm_mul, norm_mul, norm_mul,
    ← mul_max_of_nonneg _ _ (norm_nonneg c)]
  field_simp

/-- Common plane dilation corresponds to real cylinder translation and rotation. The exact
lateral covariance is invariant, including across the equator. -/
theorem origin_lateralKernel_dilation
    (c w v : ℂ) (hc : c ≠ 0) (hw : w ≠ 0) (hv : v ≠ 0) (hsep : w ≠ v) :
    gffKernel (c * w) (c * v) -
      originRadialCovariance (-Real.log ‖c * w‖) (c * v) =
        gffKernel w v - originRadialCovariance (-Real.log ‖w‖) v := by
  grind [origin_lateralKernel_normalized, mul_ne_zero, origin_lateral_normalized_separation_dilation]

end DOZZ.Proofs

end

namespace DOZZ.Proofs

/-- The inward half of a full radial path on the continuous Brownian carrier `BrownianPath`. -/
def radialPositiveHalf (A : TwoSidedPath) : BrownianPath :=
  A.comp ⟨fun t : ℝ≥0 => (t : ℝ), continuous_subtype_val⟩

/-- The outward half, parameterized by positive elapsed time. -/
def radialNegativeHalf (A : TwoSidedPath) : BrownianPath :=
  A.comp ⟨fun t : ℝ≥0 => -(t : ℝ), continuous_subtype_val.neg⟩

/-- Restricting a full path to its positive half is continuous. -/
theorem continuous_radialPositiveHalf : Continuous radialPositiveHalf :=
  ContinuousMap.continuous_precomp _

/-- Restricting a full path to its negative half is continuous. -/
theorem continuous_radialNegativeHalf : Continuous radialNegativeHalf :=
  ContinuousMap.continuous_precomp _

/-- Both halves together are a measurable embedding of the full radial path. -/
theorem measurableEmbedding_radialHalves :
    MeasurableEmbedding  fun A => (radialPositiveHalf A, radialNegativeHalf A)  := by
  apply (continuous_radialPositiveHalf.measurable.prodMk continuous_radialNegativeHalf.measurable).measurableEmbedding
  intro A A' h
  apply ContinuousMap.ext
  intro s
  by_cases hs : 0 ≤ s
  · exact congrArg (fun b : BrownianPath × BrownianPath => b.1 ⟨s, hs⟩) h
  · have he := congrArg (fun b : BrownianPath × BrownianPath => b.2 ⟨-s, by linarith⟩) h
    change A (-(-s)) = A' (-(-s)) at he
    simp_all

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (γ : ℝ) {P : Measure Ω} (a : ℝ)
  {M : Ω → Measure ℂ} {p : BrownianPath} {A' : Ω → TwoSidedPath} (b : ℝ) {A : Ω → TwoSidedPath}
  (q : ℝ) {X : BrownianPath → E} {Z : Ω → Measure ℝ} {B : ℝ → Ω → BrownianPath × BrownianPath}
  (hγ : 0 < γ) (hA' : AEMeasurable A' P) (hA : AEMeasurable A P)

/-- Process-coordinate independence is independence of the actual continuous half-paths. -/
theorem radialHalves_indepFun (hi : IndepFun (fun ω => fun t : ℝ≥0 => A ω t)
      (fun ω => fun t : ℝ≥0 => A ω (-t)) P) :
    IndepFun (fun ω => radialPositiveHalf (A ω))
      (fun ω => radialNegativeHalf (A ω)) P := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense  ℝ≥0 
  let _ := hDc.to_subtype
  let E : BrownianPath →  D → ℝ  := fun p t => p t.1
  have hmE : Measurable E := Measurable.of_eval
     fun t => ContinuousMap.measurable_eval t.1 
  have hinj : Function.Injective E := by
    intro p q hpq
    apply ContinuousMap.ext
    exact congrFun (hDd.denseRange_val.equalizer p.continuous q.continuous hpq)
  have hEmb := hmE.measurableEmbedding hinj
  let r (p : ℝ≥0 → ℝ) (t : D) := p t.1
  have hr : Measurable r := Measurable.of_eval  fun t => measurable_pi_apply t.1 
  have hd := hi.comp hr hr
  change IndepFun (E ∘  fun ω => radialPositiveHalf _ )
    (E ∘  fun ω => radialNegativeHalf _ ) P at hd
  simp_all [IndepFun_iff_Indep, ← MeasurableSpace.comap_comp]

include hA

/-- A measurable actual path half inherits the given Brownian finite laws. -/
theorem radialPositiveHalf_map_isBrownian (hB : IsBrownianReal (fun t ω => A ω t) P) :
    IsBrownianReal (fun t p => p t) (P.map (fun ω => radialPositiveHalf (A ω))) := by
  refine ⟨⟨?_⟩, ae_of_all _ fun p => p.continuous⟩
  intro I
  have he : Measurable  fun p : BrownianPath => I.restrict p  :=
    (Finset.measurable_restrict I).comp
      (Measurable.of_eval ContinuousMap.measurable_eval)
  exact ⟨he.comp_aemeasurable (by fun_prop), (AEMeasurable.map_map_of_aemeasurable he.aemeasurable (continuous_radialPositiveHalf.measurable.comp_aemeasurable hA)).trans (hB.hasLaw I).map_eq⟩

/-- The outward actual half likewise inherits its Brownian finite laws. -/
theorem radialNegativeHalf_map_isBrownian (hB : IsBrownianReal (fun t ω => A ω (-t)) P) :
    IsBrownianReal (fun t p => p t) (P.map (fun ω => radialNegativeHalf (A ω))) := by
  refine ⟨⟨?_⟩, ae_of_all _ fun p => p.continuous⟩
  intro I
  have he : Measurable  fun p : BrownianPath => I.restrict p  :=
    (Finset.measurable_restrict I).comp
      (Measurable.of_eval ContinuousMap.measurable_eval)
  exact ⟨he.comp_aemeasurable (by fun_prop), (AEMeasurable.map_map_of_aemeasurable he.aemeasurable (continuous_radialNegativeHalf.measurable.comp_aemeasurable hA)).trans (hB.hasLaw I).map_eq⟩

omit hA

/-- The Brownian finite laws determine the entire continuous Brownian path measure. -/
theorem brownianPath_measure_unique {μ μ' : Measure BrownianPath} (hμ : IsBrownianReal (fun t p => p t) μ) (hμ' : IsBrownianReal (fun t p => p t) μ') : μ = μ' := by
  apply brownianPath_measure_eq_of_process_map_eq
  let _ := (hμ'.hasLaw_eval 0).isProbabilityMeasure
  have hm : Measurable  fun p : BrownianPath => fun t => p t  :=
    Measurable.of_eval  fun t => ContinuousMap.measurable_eval t 
  have hp := isProjectiveLimit_map (P := μ) hm.aemeasurable
  simp_rw [fun I => (hμ.hasLaw I).map_eq.trans (hμ'.hasLaw I).map_eq.symm] at hp
  exact hp.unique (isProjectiveLimit_map  hm.aemeasurable)

include hA hA' in
/-- Independent Brownian halves determine the full two-sided radial law, on any given
probability space. The independence asserted here is precisely the source radial independence. -/
theorem twoSidedRadial_map_unique (hBp : IsBrownianReal (fun t ω => A ω t) P) (hBn : IsBrownianReal (fun t ω => A ω (-t)) P) (hBp' : IsBrownianReal (fun t ω => A' ω t) P) (hBn' : IsBrownianReal (fun t ω => A' ω (-t)) P) (hi : IndepFun (fun ω => fun t : ℝ≥0 => A ω t)
      (fun ω => fun t : ℝ≥0 => A ω (-t)) P) (hi' : IndepFun (fun ω => fun t : ℝ≥0 => A' ω t)
      (fun ω => fun t : ℝ≥0 => A' ω (-t)) P) : P.map A = P.map A' := by
  let _ := (hBp.hasLaw_eval 0).isProbabilityMeasure
  have heP := brownianPath_measure_unique (radialPositiveHalf_map_isBrownian hA hBp) (radialPositiveHalf_map_isBrownian hA' hBp')
  have heN := brownianPath_measure_unique (radialNegativeHalf_map_isBrownian hA hBn) (radialNegativeHalf_map_isBrownian hA' hBn')
  apply measurableEmbedding_radialHalves.map_injective
  rw [AEMeasurable.map_map_of_aemeasurable
    measurableEmbedding_radialHalves.measurable.aemeasurable hA,
    AEMeasurable.map_map_of_aemeasurable
      measurableEmbedding_radialHalves.measurable.aemeasurable hA']
  change P.map (fun ω => (_, _)) =
    P.map fun ω => (_, _)
  have hpair := (radialHalves_indepFun hi).map_prod_eq_prod_map_map (continuous_radialPositiveHalf.measurable.comp_aemeasurable hA) (continuous_radialNegativeHalf.measurable.comp_aemeasurable hA)
  have hpair' := (radialHalves_indepFun hi').map_prod_eq_prod_map_map (continuous_radialPositiveHalf.measurable.comp_aemeasurable hA') (continuous_radialNegativeHalf.measurable.comp_aemeasurable hA')
  change P.map (fun ω => (radialPositiveHalf _, radialNegativeHalf _)) =
    (P.map fun ω => radialPositiveHalf _).prod
      (P.map fun ω => radialNegativeHalf _) at hpair
  aesop

include hγ in
/-- The subcritical charge range bounds every source radial exponent by its charge-two
comparison exponent. The charge-two path weight is only a deterministic comparison function. -/
theorem lateralWindowBound_le_charge_two (A : TwoSidedPath) (hγ2 : γ ≤ 2) :
    lateralWindowBound γ a b A ≤ lateralWindowBound 2 a b A := by
  have hcoef : |γ * Q γ| ≤ 4 := by
    rw [gamma_mul_Q_eq hγ.ne', abs_of_nonneg (by positivity)]
    nlinarith
  unfold lateralWindowBound
  rw [show |(2 : ℝ) * Q 2| = 4 by norm_num [Q], abs_of_pos hγ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  gcongr

include hA hA' in
/-- Equal full radial laws give equal attenuation means at every fixed comparison order. -/
theorem lateralMomentAttenuation_mean_eq_of_map_eq (hLaw : P.map A = P.map A') :
     ∫⁻ ω, lateralMomentAttenuation γ a b q (A ω) ∂P  =
      ∫⁻ ω, lateralMomentAttenuation γ a b q (A' ω) ∂P := by
  have hm := measurable_lateralMomentAttenuation γ a b q
  have he := lintegral_map' hm.aemeasurable hA
  grind [lintegral_map', hm.aemeasurable]

/-- For a family of source radial witnesses with bounded charges and moment orders, the
comparison factor has a single strictly positive lower mean. This closes the radial uniformity
input in annular moment transfer without any estimate on the chaos itself. -/
theorem lateralMomentAttenuation_uniform_lower {Kγ Kq : Set ℝ} (hKγ : Kγ.Nonempty) (A : ℝ → Ω → TwoSidedPath) (hA : ∀ γ ∈ Kγ, AEMeasurable (A γ) P) (hBp : ∀ γ ∈ Kγ, IsBrownianReal (fun t ω => A γ ω t) P) (hBn : ∀ γ ∈ Kγ, IsBrownianReal (fun t ω => A γ ω (-t)) P) (hi : ∀ γ ∈ Kγ, IndepFun (fun ω => fun t : ℝ≥0 => A γ ω t)
      (fun ω => fun t : ℝ≥0 => A γ ω (-t)) P) (hγ : ∀ γ ∈ Kγ, 0 < γ ∧ γ ≤ 2) {R : ℝ} (hR : 0 ≤ R) (hq : ∀ q ∈ Kq, |q| ≤ R) :
    ∃ η , 0 < η ∧ ∀ γ ∈ Kγ, ∀ q ∈ Kq,
      ENNReal.ofReal η ≤ ∫⁻ ω, lateralMomentAttenuation γ a b q (A γ ω) ∂P := by
  obtain ⟨γ₀, hγ₀⟩ := hKγ
  let _ := ((hBp γ₀ hγ₀).hasLaw_eval 0).isProbabilityMeasure
  have hm := lateralMomentAttenuation_mean_bounds 2 a b R (hA γ₀ hγ₀)
  have hmt  := (lt_of_le_of_lt hm.2 (by simp : (1 : ℝ≥0∞) < ⊤)).ne
  refine ⟨(∫⁻ ω, lateralMomentAttenuation 2 a b R _ ∂P).toReal, ENNReal.toReal_pos hm.1.ne' hmt, ?_⟩
  intro γ hγm q hqm
  rw [ENNReal.ofReal_toReal hmt, lateralMomentAttenuation_mean_eq_of_map_eq 2 a b R (by fun_prop) (by fun_prop) (twoSidedRadial_map_unique (by fun_prop) (by fun_prop) (hBp γ₀ hγ₀) (hBn γ₀ hγ₀) (hBp γ hγm) (hBn γ hγm) (hi γ₀ hγ₀) (hi γ hγm))]
  exact lintegral_mono fun ω =>  by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [abs_of_nonneg hR, neg_mul, neg_mul]
      apply neg_le_neg
      exact mul_le_mul (hq q hqm) (lateralWindowBound_le_charge_two γ a b (hγ γ hγm).1 _ (hγ γ hγm).2)
        (lateralWindowBound_nonneg ..) hR 

/-- The source witnesses can be chosen from arbitrary given lateral chaos. A uniform annular
GMC estimate, stated for every source witness, is sufficient for the entire translated interval
conclusion. No decomposition theorem is consumed. -/
theorem lateralGMC_uniform_interval_moments_of_all_source_annular {Kγ Kq : Set ℝ} (hKq : IsCompact Kq) {Z : ℝ → Ω → Measure ℝ} (hZ : ∀ γ ∈ Kγ, IsLateralGMCOf P γ (Z γ)) {C : ℝ≥0∞} (hC : C < ⊤) (hAnnular : ∀ γ ∈ Kγ, ∀ q ∈ Kq, ∀ X M,
      IsSourceLateralProjection P X γ M (Z γ) →
       ∫⁻ ω,  M ω (lateralLogAnnulus a b)  ^ q ∂P  ≤ C) :
    ∃ C' , C' < ⊤ ∧ ∀ γ ∈ Kγ, ∀ q ∈ Kq, ∀ t ,
       ∫⁻ ω,  Z γ ω (Ioc (a + t) (b + t))  ^ q ∂P  ≤ C' := by
  classical
  have hex (γ : ℝ) : ∃ X , ∃ M ,
      γ ∈ Kγ → IsSourceLateralProjection P X γ M (Z γ) := by
    by_cases hγ : γ ∈ Kγ
    · obtain ⟨X, M, hs⟩ := (hZ γ hγ).2.2.2.2.2.2.2.2
      grind
    simp_all
  choose X M hS using hex
  classical
  by_cases hneγ : Kγ.Nonempty
  · by_cases hneq : Kq.Nonempty
    · have hex (γ : ℝ) : ∃ A : Ω → TwoSidedPath, γ ∈ Kγ →
          AEMeasurable A P ∧
          IsBrownianReal (fun t ω => A ω t) P ∧
          IsBrownianReal (fun t ω => A ω (-t)) P ∧
          IndepFun (fun ω => fun t : ℝ≥0 => A ω (t : ℝ))
            (fun ω => fun t : ℝ≥0 => A ω (-(t : ℝ))) P ∧
          IndepFun A (Z γ) P ∧
           ∀ᵐ ω ∂P, Z γ ω = lateralProjectedGMC γ (A ω) (M γ ω)  := by
        by_cases hγ : γ ∈ Kγ
        · obtain ⟨A, hA⟩ :=  show ∃ A : Ω → TwoSidedPath, AEMeasurable A P ∧ IsBrownianReal _ P ∧ IsBrownianReal _ P ∧ IndepFun _ _ P ∧ IndepFun A _ P ∧  ∀ᵐ ω ∂P, ( Z γ  : Ω → Measure ℝ) ω = lateralProjectedGMC ..  by
              obtain ⟨_, _, A, _, hA, _, hBp, hBn, hi, _, hInd, he⟩ :=  hS γ hγ 
              exact ⟨A, hA, hBp, hBn, hi,
                hInd.congr (by simp)
                  (he.mono fun _ h => h.symm), he⟩ 
          grind
        simp_all
      choose A hA using hex
      obtain ⟨R, hR, hq⟩ :=  show ∃ R , 0 ≤ R ∧ ∀ q ∈ Kq, |q| ≤ R by
          obtain ⟨q₀, hq₀, hmax⟩ := hKq.exists_isMaxOn hneq continuous_abs.continuousOn
          exact ⟨|q₀|, abs_nonneg _, fun q hq => hmax hq⟩ 
      obtain ⟨η, hη, hRadial⟩ := lateralMomentAttenuation_uniform_lower (P := P) a b hneγ A (fun γ hγ => (hA γ hγ).1) (fun γ hγ => (hA γ hγ).2.1) (fun γ hγ => (hA γ hγ).2.2.1) (fun γ hγ => (hA γ hγ).2.2.2.1) (fun γ hγ => ⟨(hZ γ hγ).1, (hZ γ hγ).2.1.le⟩) hR hq
      refine ⟨C / ENNReal.ofReal η,
        ENNReal.div_lt_top hC.ne (by positivity), ?_⟩
      intro γ hγ q hq t
      rw [lateralGMC_interval_moment_translation_eq a b q (hZ γ hγ) t]
      exact (show  ∫⁻ ω,  (Z γ) ω _  ^ q ∂P  ≤ (∫⁻ ω,  (M γ) ω _  ^ q ∂P) / ENNReal.ofReal η by
          apply (ENNReal.le_div_iff_mul_le
            (Or.inl (by positivity))
            (Or.inl ENNReal.ofReal_ne_top)).mpr
          rw [mul_comm]
          exact le_trans (mul_le_mul' (hRadial γ hγ q hq) le_rfl) (lateral_interval_moment_annular_comparison γ a b q ((fun γ hγ => (hA γ hγ).1) γ hγ) (hZ γ hγ).2.2.2.1 ((fun γ hγ => (hA γ hγ).2.2.2.2.1) γ hγ) ((fun γ hγ => (hA γ hγ).2.2.2.2.2) γ hγ) (Eventually.mono (show ∀ᵐ ω ∂P, ∀ a b : ℝ, (Z γ) ω _ < ⊤ by
              filter_upwards [(hZ γ hγ).2.2.2.2.1] with ω hω a b
              exact (measure_mono Ioc_subset_Icc_self).trans_lt (hω ..)) fun x h => h ..))).trans (ENNReal.div_le_div_right ((fun γ hγ q hq => hAnnular γ hγ q hq _ _ (hS γ hγ)) γ hγ q hq) _)
    · refine ⟨0, by simp, ?_⟩
      intro γ hγ q hq
      exact False.elim (hneq ⟨q, hq⟩)
  · refine ⟨0, by simp, ?_⟩
    intro γ hγ
    exact False.elim (hneγ ⟨γ, hγ⟩)

include hγ

/-- If the unit-volume reflection moment tends to one at `Q`, then the full probabilistic
reflection coefficient tends to `-1`. -/
theorem reflectionR_tendsto_Q_of_reflectionBarR {μ : ℝ} (hμ : 0 < μ) (hBar : Tendsto
      (fun α  => reflectionBarR P γ α (B α) Z)
      (𝓝[<] (Q γ)) (𝓝 1)) :
    Tendsto (fun α  => reflectionR P γ μ α (B α) Z)
      (𝓝[<] (Q γ)) (𝓝 (-1)) := by
  let p  := (reflectionExponent γ)
  have hp0 : Tendsto p (𝓝[<] (Q γ)) _ := (show Tendsto (fun α : ℝ => reflectionExponent ..) _ (𝓝 0) by
                                           simpa [reflectionExponent] using (show ContinuousAt (fun α : ℝ => reflectionExponent γ α) (Q γ) by
                                               unfold reflectionExponent
                                               fun_prop).tendsto).mono_left nhdsWithin_le_nhds
  have hpPos : ∀ᶠ α  in 𝓝[<] (Q γ), 0 < p α := by
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hαQ : α < Q γ := by assumption
    dsimp [p, reflectionExponent]
    positivity
  have hnegp : Tendsto (fun α : ℝ => ((-p α : ℝ) : ℂ))
      (𝓝[<] (Q γ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · convert (show Continuous (fun x : ℝ => ((-x : ℝ) : ℂ)) by fun_prop).continuousAt.tendsto.comp hp0 using 1
      · rfl
      simp
    · filter_upwards [hpPos] with α hα
      simp only [mem_compl_iff, mem_singleton_iff]
      exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hα.ne')
  have hgammaReal : Tendsto
      (fun α  => p α * Real.Gamma (-p α))
      (𝓝[<] (Q γ)) (𝓝 (-1)) := by
    have h := (show Tendsto
      (fun α  => -(p α * Real.Gamma (-p α)))
      (𝓝[<] (Q γ)) (𝓝 1) by
        have hre := Complex.continuous_re.continuousAt.tendsto.comp (Complex.tendsto_self_mul_Gamma_nhds_zero.comp hnegp)
        have hEq : (fun α  => Complex.re
            ((-p α : ℝ) * Complex.Gamma (-p α : ℝ))) =
            (fun α => -(p α * Real.Gamma (-p α))) := by
          funext α
          rw [Complex.Gamma_ofReal]
          simp
        have hre' : Tendsto (fun α  => Complex.re
            ((-p α : ℝ) * Complex.Gamma (-p α : ℝ)))
            (𝓝[<] (Q γ)) (𝓝 1) := by
          assumption
        grind).neg
    grind
  have hprod : Tendsto
      (fun α  => μ ^ p α * (p α * Real.Gamma (-p α)) *
        reflectionBarR P γ α (B α) Z)
      (𝓝[<] (Q γ)) (𝓝 (-1)) := by
    have h := ((show Tendsto .. by simpa using (Real.continuousAt_const_rpow   hμ.ne').tendsto.comp hp0).mul hgammaReal).mul hBar
    grind
  simp_all [reflectionR, p, mul_comm, mul_left_comm]

/-- The zero-drift moment limit (`DOZZ.reflectionMoment_zeroDrift_tendsto_one`),
reparameterized by `ν = Q γ - α`, implies the endpoint limit for the full reflection
coefficient. -/
theorem reflectionR_tendsto_Q_of_zeroDriftMoment {μ : ℝ} (hμ : 0 < μ) (hMoment : Tendsto
      (fun ν  =>
        (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ
          (B (Q γ - ν)) Z ω) (2 * ν / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun α  => reflectionR P γ μ α (B α) Z)
      (𝓝[<] (Q γ)) (𝓝 (-1)) := by
  have hQsub : Tendsto (fun α  => Q γ - α)
      (𝓝[<]  Q γ ) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (show ContinuousAt (fun α  => Q γ - α) (Q γ) by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      grind
  exact reflectionR_tendsto_Q_of_reflectionBarR γ hγ hμ (by
      have hcomp := hMoment.comp hQsub
      rw [show (fun α  => reflectionBarR ..) =
           fun α =>
            (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ
              (B (Q γ - (Q γ - α))) Z ω)
              (2 * (Q γ - α) / γ) ∂P).toReal  by
          simp [reflectionBarR, reflectionExponent]]
      assumption)

end DOZZ.Proofs
