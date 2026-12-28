module

public import DOZZ.Brownian.ReflectionExponentBounds
public import Mathlib.Algebra.Order.Floor.Semiring
public import DOZZ.Brownian.ReflectionJointInputLaw
public import DOZZ.Brownian.LastExitReferenceKernel
import DOZZ.Brownian.Williams.MaximumGeometry
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Brownian.Williams.ThinBand
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.ConditionedFutureKernelMarkov
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DOZZ.Brownian.ConditionedFDDMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Brownian.Williams.Disintegration
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DOZZ.Brownian.Williams.ConditionedBandFinite
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Brownian.Lateral.CutoffLaw
public import DOZZ.Brownian.Lateral.CircleProjection
public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail

@[expose] public noncomputable section

open Set Function MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Distributions

namespace DOZZ.Proofs

/-- The half-open dyadic cell indexed by the integer part of `2^n L`. -/
def dyadicLastExitCell (n k : ℕ) : Set ℝ≥0 :=
  {L | Nat.floor ((L : ℝ) * (2 : ℝ) ^ n) = k}

variable {B : Measure BrownianPath} {ρ : ℝ} {V E : Type*} [SFinite B] {P : Measure BrownianPath}
  (c t : ℝ) [MeasurableSpace E] {ν : ℝ} (γ : ℝ) [MeasurableSpace V] (n : ℕ) (hν : 0 < ν)
  (hρ : 0 < ρ) (f : BoundedContinuousFunction ℂ ℝ) {xs : ℕ → ℝ} {x : ℂ}
  (hfc : HasCompactSupport (f : ℂ → ℝ)) (hxlim : Tendsto xs atTop (𝓝 0)) {A : Set (Fin n → ℝ)}
  (hA : MeasurableSet A)

/-- The floor-indexed definition is exactly the usual left-closed, right-open dyadic interval. -/
theorem mem_dyadicLastExitCell_iff_interval (k : ℕ) (L : ℝ≥0) :
    L ∈ dyadicLastExitCell n k ↔
       k / 2 ^ n  ≤ (L : ℝ) ∧
        L < ((k + 1 : ℕ) : ℝ) / 2 ^ n := by
  change Nat.floor (_ * (2 : ℝ) ^ n) = k ↔ _
  have ha : 0 < (2 : ℝ) ^ n := by positivity
  rw [Nat.floor_eq_iff (by positivity)]
  simp [div_le_iff₀ ha, lt_div_iff₀ ha]

/-- Strict avoidance in the rational future coordinates. -/
def brownianRationalFutureAbove (c : ℝ) : Set (ℚ → ℝ) :=
  ⋂ r : ℚ, if _hr : 0 < (r : ℝ) then {y | c < y r} else Set.univ

theorem measurableSet_brownianRationalFutureAbove :
    MeasurableSet (brownianRationalFutureAbove c) := by
  apply MeasurableSet.iInter
  intro r
  by_cases hr : 0 < r
  · measurability
  · simp [hr]

def brownianReferenceRationalEvalMap (x : ℝ) :
    BrownianPath → (ℚ → ℝ) := fun q =>
      brownianUpperConditionedPositiveRationalEvals x q

/-- The deterministic-time Brownian reference kernel's future, restricted to avoiding `c` and
recentered by `c`, has the reference law started from `x-c`. -/
theorem brownianUpperConditionedReferenceFutureKernel_avoidance_shift_lintegral (hB : IsBrownianReal (fun t p => p t) B) {x : ℝ} (hc : 0 < c) (hcx : c < x) {G : (ℚ → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ y, (brownianRationalFutureAbove c).indicator
        (fun z => G (fun r => z r - c)) y ∂
          brownianUpperConditionedReferenceFutureKernel B ν hν x) =
      ENNReal.ofReal (lastExitAvoidanceFactor ν c x) *
        ∫⁻ y, G y ∂brownianUpperConditionedReferenceFutureKernel B ν hν (x - c) := by
  classical
  let E  :=  brownianUpperConditionedPositiveRationalEvals x 
  let A := brownianRationalFutureAbove c
  let H (y : ℚ → ℝ) := G fun r => y r - c
  let R  := E ⁻¹' A
  let S  := brownianPathStrictlyBelow (x - c)
  have hEval : Measurable E := measurable_brownianUpperConditionedPositiveRationalEvals.comp
                                 ((measurable_const ).prodMk measurable_id)
  have hS : MeasurableSet S := measurableSet_brownianPath_below _
  have hH : Measurable H := by
    fun_prop
  have hIntegrand  := hH.indicator (measurableSet_brownianRationalFutureAbove c : MeasurableSet A)
  have hAvoid : ∀ᵐ q ∂brownianBelowConditionedLaw B ν x, q ∈ R ↔ q ∈ S := by
    filter_upwards [ (show ∀ᵐ q ∂brownianBelowConditionedLaw .., q ∈ brownianPositiveRationalBelow (x - c) ↔ q ∈ brownianPathStrictlyBelow (x - c) by
        classical
        let D  := driftedBrownianPath (-ν)
        let R  := brownianPositiveRationalBelow (x - c)
        let S  := brownianPathStrictlyBelow (x - c)
        have hS : MeasurableSet S := measurableSet_brownianPath_below _
        have hdiff  := (show MeasurableSet (brownianPositiveRationalBelow (x - c)) by
            apply MeasurableSet.iInter
            intro r
            by_cases hr : 0 < (r : ℝ)
            · simp only [dite_eq_left hr]
              exact measurableSet_lt (ContinuousMap.measurable_eval
                _)
                measurable_const
            · simp [hr]).diff hS
        have hD : Measurable D := continuous_driftedBrownianPath.measurable.comp
          (measurable_const.prodMk measurable_id)
        have hM  :=
          aemeasurable_driftedBrownianMaximum hν hB
        have hmap  :=
          brownianPath_globalMaximum_map hν hB
        let _ := noAtoms_brownianMaximumReferenceLaw (ν := ν)
        have hmaxzero : B {p | driftedBrownianMaximum ν p = (x - c)} = 0 := by
          have hsingle := congrArg (fun m : Measure ℝ => m {(x - c)}) hmap
          rw [Measure.map_apply_of_aemeasurable hM (by measurability)] at hsingle
          simpa only [Set.preimage, mem_singleton_iff, measure_singleton] using hsingle
        have hmaxae : ∀ᵐ p ∂B, driftedBrownianMaximum ν p ≠ (x - c) := by
          apply ae_iff.mpr
          grind
        have hrawae : ∀ᵐ p ∂B, p ∉ D ⁻¹' (R \ S) := by
          filter_upwards [hmaxae, hB.eval_zero_ae_eq_zero] with p hmax hp0
          intro hp
          change _ ∈ R \ S at hp
          have hrat : ∀ r : ℚ, ∀ hr : 0 < (r : ℝ),
              D p ⟨(r : ℝ), hr.le⟩ < (x - c) := by
            grind [brownianPositiveRationalBelow, Set.mem_iInter]
          have hweak : ∀ (t : ℝ≥0), ((D p) : BrownianPath) t ≤ (x - c) := by
              have hq0 : (D p) 0 = 0 := (by simp [D, driftedBrownianPath, hp0])
              intro t
              by_contra hnot
              have hgt : (x - c) < _ := lt_of_not_ge hnot
              have htpos : 0 < (t : ℝ) := by
                by_contra h
                have ht0 : t = 0 := by
                  simp_all
                grind
              let F (r : ℝ) := ((D p) : BrownianPath) ⟨max r 0, by positivity⟩
              have hF : Continuous F := by
                fun_prop
              have hF_eval r hr : F r = ((D p) : BrownianPath) ⟨r, hr⟩ := by
                grind
              let U  := {r | 0 < r ∧ (x - c) < F r}
              have hU : IsOpen U := isOpen_Ioi.inter (isOpen_Ioi.preimage hF)
              obtain ⟨r, hrU⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨t, by
                  refine ⟨htpos, ?_⟩
                  rw [hF_eval (t : ℝ) t.2]
                  assumption⟩
              grind
          have ⟨t, ht⟩ : ∃ t , (x - c) ≤ D p t := by
            by_contra hn
            apply hp.2
            intro t
            grind
          have hEq  := le_antisymm (hweak t) ht
          have hbound : BddAbove (Set.range (D p)) :=
            ⟨(x - c), fun z hz => by
              grind⟩
          have hsup : driftedBrownianMaximum ν p =
              sSup (Set.range fun u : ℝ≥0 => D p u) := by
            unfold driftedBrownianMaximum
            simp [D, driftedBrownianPath, sub_eq_add_neg]
          have hle : driftedBrownianMaximum ν p ≤ (x - c) := by
            grind [csSup_le, Set.range_nonempty]
          have hge  := hEq.symm.trans_le ((le_csSup hbound (Set.mem_range_self t)).trans_eq hsup.symm)
          grind
        have hraw : B (D ⁻¹' (R \ S)) = 0 := by
          have hraw' := ae_iff.mp hrawae
          have hset : {p | ¬ p ∉ D ⁻¹' (R \ S)} = D ⁻¹' (R \ S) := by
            grind
          grind
        have hzeroLaw : brownianBelowConditionedLaw B ν x (R \ S) = 0 := by
          rw [brownianBelowConditionedLaw, Measure.smul_apply, smul_eq_mul,
            Measure.map_apply hD hdiff, Measure.restrict_apply (hD hdiff)]
          grind [measure_mono_null, Set.inter_subset_left]
        have hSR : S ⊆ R := by
          grind [brownianPositiveRationalBelow, brownianPathStrictlyBelow, Set.mem_iInter]
        have hsetNot : {q | ¬ q ∉ R \ S} = R \ S := by
          grind
        have hnot : ∀ᵐ q ∂brownianBelowConditionedLaw B ν x, q ∉ R \ S := by
          apply ae_iff.mpr
          grind
        grind) ] with q hq
    have hiff : E q ∈ A ↔ q ∈ brownianPositiveRationalBelow (x - c) := by
      show brownianReferenceRationalEvalMap x q ∈ brownianRationalFutureAbove c ↔ q ∈ brownianPositiveRationalBelow _
      constructor
      · intro h
        simp only [brownianPositiveRationalBelow, Set.mem_iInter]
        simp only [brownianRationalFutureAbove, Set.mem_iInter] at h
        intro r
        by_cases hr : 0 < (r : ℝ)
        · have hh := h r
          simp only [hr, dite_eq_left, Set.mem_ofPred_eq] at hh ⊢
          have heval : brownianReferenceRationalEvalMap x q r =
              x - q ⟨(r : ℝ), hr.le⟩ := by
            simp [brownianReferenceRationalEvalMap,
              brownianUpperConditionedPositiveRationalEvals,
              brownianUpperConditionedPositivePath, max_eq_left hr.le]
          linarith
        grind
      · intro h
        simp only [brownianRationalFutureAbove, Set.mem_iInter]
        simp only [brownianPositiveRationalBelow, Set.mem_iInter] at h
        intro r
        by_cases hr : 0 < (r : ℝ)
        · have hh := h r
          simp only [hr, dite_eq_left, Set.mem_ofPred_eq] at hh ⊢
          have heval : brownianReferenceRationalEvalMap x q r =
              x - q ⟨(r : ℝ), hr.le⟩ := by
            simp [brownianReferenceRationalEvalMap,
              brownianUpperConditionedPositiveRationalEvals,
              brownianUpperConditionedPositivePath, max_eq_left hr.le]
          linarith
        grind
    grind
  have hMapX := brownianUpperConditionedReferenceFutureKernel_apply_conditioned
    B ν x hν (by linarith)
  have hMapXc := brownianUpperConditionedReferenceFutureKernel_apply_conditioned
    B ν (x - c) hν (sub_pos.mpr hcx)
  have hEvalXc : Measurable  fun q : BrownianPath =>
      brownianUpperConditionedPositiveRationalEvals (x - c) q  :=
    measurable_brownianUpperConditionedPositiveRationalEvals.comp
      ((measurable_const (a := x - c)).prodMk measurable_id)
  calc
    _ =
      ∫⁻ q, A.indicator H (E q) ∂brownianBelowConditionedLaw B ν x := by
        grind [lintegral_map]
    _ = ∫⁻ q, R.indicator (fun q => G fun r => E q r - c) q ∂
        brownianBelowConditionedLaw B ν x := by
        rfl
    _ = ∫⁻ q, S.indicator (fun q => G fun r => E q r - c) q ∂
        brownianBelowConditionedLaw B ν x := by
        apply lintegral_congr_ae
        filter_upwards [hAvoid] with q hq
        simp [Set.indicator_apply, hq]
    _ = _ := Eq.trans (by
          rw [lintegral_indicator hS]
          apply lintegral_congr
          intro q
          congr 1
          funext r
          simp [E,           brownianUpperConditionedPositiveRationalEvals,
            brownianPathRationalEvals, brownianUpperConditionedPositivePath, sub_sub]
         ; ring) ((brownianBelowConditionedLaw_avoidance_shift_integral x hν hB hc hcx (hG.comp measurable_brownianPathRationalEvals)).trans (by
rw [hMapXc, lintegral_map hG hEvalXc]
rfl))

def lastExitRationalShift (c : ℝ) (y : ℚ → ℝ) : ℚ → ℝ :=
  fun r => y r - c

/-- A sequence-valued future test after subtracting the barrier. -/
def lastExitShiftedFutureTest (c : ℝ) (C : Set (ℚ → ℝ)) :
    (ℚ → ℝ) → ℝ :=
  fun y => (C.indicator (fun _ : ℚ → ℝ => (1 : ℝ))) (lastExitRationalShift c y)

theorem measurable_lastExitRationalShift :
    Measurable (lastExitRationalShift c) := by
  apply measurable_pi_iff.mpr
  intro r
  exact (measurable_pi_apply r).sub measurable_const

theorem measurableSet_brownianReferenceAvoidanceAndTest {C : Set (ℚ → ℝ)} (hC : MeasurableSet C) :
    MeasurableSet {y  |
      y ∈ brownianRationalFutureAbove c ∧ lastExitRationalShift c y ∈ C} := (measurableSet_brownianRationalFutureAbove c).inter
                                                                        (hC.preimage (measurable_lastExitRationalShift c))

/-- A positive-coordinate entrance state has no atom at any prescribed real value. -/
theorem ae_conditionedPositiveStateAt_ne (hP : IsNegativeConditionedBrownianLaw ν P) {t : ℝ≥0} (ht : 0 < (t : ℝ)) (a : ℝ) :
    ∀ᵐ p ∂P, conditionedPositiveStateAt t p ≠ a := by
  let times : Fin 1 → ℝ≥0 := fun _ => t
  let X : BrownianPath → Fin 1 → ℝ := fun p _ => - p t 
  let f : (Fin 1 → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal
    (max 0 (conditionedPositiveFDDDensity ν [t] [z 0]))
  have hfdd := negativeConditionedLaw_positiveFDD hP (by norm_num) times (fun _ => ht) (by
      intro i j hij
      grind)
  have hfd : P.map X =
      volume.withDensity f := by
    assumption
  have hcoord : Measurable  fun z : Fin 1 → ℝ => _  := measurable_pi_apply 0
  have hX : Measurable X := by
    fun_prop
  have hstate : P.map (conditionedPositiveStateAt t) =
      (volume.withDensity f).map
        _ := Eq.trans (by
                             rw [Measure.map_map hcoord hX]
                             rfl) (congrArg _ hfd)
  have hcoordSet :
      (fun z  => z 0) ⁻¹'  {a}  =
        {z : Fin 1 → ℝ | z 0 = a} := by
    rfl
  have hnull : volume
      {z : Fin 1 → ℝ | z 0 = a} = 0 := by
    have hpi :  {z : Fin 1 → ℝ | z 0 = a}  =
        Set.pi Set.univ  fun _  =>  {a}   := by
      ext z
      simp
    simp [hpi, volume_pi_pi]
  have hset : MeasurableSet  {z : Fin 1 → ℝ | _ = a}  :=
    (measurableSet_singleton a).preimage (measurable_pi_apply 0)
  have hdensityNull : (volume.withDensity f)
      {z  | z 0 = a} = 0 := by
    rw [withDensity_apply f hset]
    have hrestrict  := Measure.restrict_eq_zero.mpr hnull
    rw [hrestrict]
    simp
  have hstateNull : (P.map (conditionedPositiveStateAt t)) {a} = 0 := by
    simp_all
  grind [Measure.map_apply, measurable_conditionedPositiveStateAt, measurableSet_singleton, measure_eq_zero_iff_ae_notMem]

/-- Probability densities converging pointwise transport every bounded measurable test. -/
theorem tendsto_lintegral_probabilityDensity_test {μ : Measure E} {f : ℕ → E → ℝ≥0∞} {g : E → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (hfm : ∀ n, (∫⁻ x, f n x ∂μ) = 1) (hgm : (∫⁻ x, g x ∂μ) = 1) (hfg : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {F : E → ℝ≥0∞} (hF : Measurable F) {K : ℝ≥0∞} (hK : K ≠ ∞) (hbound : ∀ x, F x ≤ K) :
    Tendsto (fun n => ∫⁻ x, f n x * F x ∂μ) atTop
      (𝓝 (∫⁻ x, g x * F x ∂μ)) := by
  let A (n : ℕ) (x : E) := min (f n x) (g x)
  have hA n : Measurable (A n) := (hf n).min hg
  have hAm n : (∫⁻ x, A n x ∂μ) ≠ ∞ := ne_top_of_le_ne_top
    (hgm ▸ ENNReal.one_ne_top) (lintegral_mono fun x => min_le_right _ _)
  have hAlim x : Tendsto (fun n => A n x) atTop (𝓝 (g x)) := by
    simpa using (hfg x).min (tendsto_const_nhds (x := g x))
  have hJ : Tendsto (fun n => ∫⁻ x, A n x ∂μ) atTop (𝓝 1) := by
    rw [← hgm]
    exact tendsto_lintegral_of_dominated_convergence g hA
      (fun n => ae_of_all _ fun x => min_le_right _ _)
      (hgm ▸ ENNReal.one_ne_top) (ae_of_all _ hAlim)
  have hAP n : Measurable (fun x => _ * F x) := (hA n).mul hF
  have hT : Tendsto (fun n => ∫⁻ x, A n x * F x ∂μ) atTop
      (𝓝 (∫⁻ x, g x * F x ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x => K * g x) hAP ?_
      (by simp_all) ?_
    · intro n
      exact ae_of_all _ fun x =>
       (mul_le_mul' (min_le_right _ _) (hbound x)).trans_eq (mul_comm _ _)
    · filter_upwards [ae_lt_top hg (hgm ▸ ENNReal.one_ne_top)] with x hx
      exact ENNReal.Tendsto.mul (hAlim x)
        (Or.inr (ne_top_of_le_ne_top hK (hbound x)))
        tendsto_const_nhds
        (Or.inr hx.ne)
  have hres : Tendsto (fun n => K * (1 - ∫⁻ x, A n x ∂μ)) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.sub (tendsto_const_nhds ) hJ
        (Or.inl ENNReal.one_ne_top)) (Or.inr hK)
    simp_all
  have hupper n : (∫⁻ x, f n x * F x ∂μ) ≤
      (∫⁻ x, A n x * F x ∂μ) + K * (1 - ∫⁻ x, A n x ∂μ) := by
    rw [show (fun x => f .. * F x) =
        (fun x => A .. * F x + (f .. - A ..) * F x) by
        funext x
        rw [← add_mul, add_tsub_cancel_of_le (min_le_left ..)], lintegral_add_left (hAP n)]
    apply add_le_add le_rfl
    exact (lintegral_mono fun x =>
           (mul_le_mul' le_rfl (hbound x)).trans_eq (mul_comm _ _)).trans_eq (by
            have hm : Measurable (fun x => _ - A ..) := (hf n).sub (hA n)
            rw [lintegral_const_mul K hm,
              lintegral_sub (hA n) (hAm n)
                (ae_of_all _ fun x => min_le_left ..), hfm n])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hT (by simpa using hT.add hres)
    (fun n => lintegral_mono fun x =>
     mul_le_mul' (min_le_left ..) le_rfl) hupper

include hν hxlim hA

/-- The finite Doob probability measures converge on every measurable set to the entrance
finite-dimensional law. -/
theorem brownianDoobFinitePDF_measure_tendsto_entrance_event {Q : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) (hQ : IsNegativeConditionedBrownianLaw ν Q) {ds : Fin n → ℝ≥0} (hds : ∀ i, 0 < ds i) (hxs : ∀ k, 0 < xs k) :
    Tendsto
      (fun k => (volume.withDensity (brownianDoobFinitePDF ν n ds (xs k))) A)
      atTop
      (𝓝 ((volume.withDensity (brownianEntranceFinitePDF ν n ds)) A)) := by
  have htest := tendsto_lintegral_probabilityDensity_test (μ := volume) (F := A.indicator fun x => 1) (K := (1 : ℝ≥0∞)) (fun k => measurable_brownianDoobFinitePDF (ν := ν) hν n _ ds hds (hxs k)) (measurable_brownianEntranceFinitePDF (ds := ds) ν hν n hds) (fun k => lintegral_brownianDoobFinitePDF_one (P := P) (ν := ν) hν n _ ds hds (hxs k) hB) (lintegral_brownianEntranceFinitePDF_one (Q := Q) (ds := ds) ν hν n hds hQ) (fun ys => (brownianDoobFinitePDF_tendsto_entrance (ds := ds) ν hν n hds ys).comp (tendsto_nhdsWithin_iff.mpr
                                                                        ⟨hxlim, Filter.Eventually.of_forall hxs⟩)) (measurable_const.indicator hA) ENNReal.one_ne_top fun ys => by by_cases hy : ys ∈ A <;> simp [hy]
  have hleft k :
      (volume.withDensity (brownianDoobFinitePDF ν n ds (xs k))) A =
        ∫⁻ ys, brownianDoobFinitePDF ν n ds (xs k) ys *
          A.indicator (fun _  => (1 : ℝ≥0∞)) ys ∂volume := by
    rw [withDensity_apply _ hA, ← lintegral_indicator hA]
    apply lintegral_congr
    intro ys
    by_cases hy : ys ∈ A <;> simp [hy]
  have hright :
      (volume.withDensity (brownianEntranceFinitePDF ν n ds)) A =
        ∫⁻ ys, brownianEntranceFinitePDF ν n ds ys *
          A.indicator (fun _  => (1 : ℝ≥0∞)) ys ∂volume := by
    rw [withDensity_apply _ hA, ← lintegral_indicator hA]
    apply lintegral_congr
    intro ys
    by_cases hy : ys ∈ A <;> simp [hy]
  grind

/-- Finite rational projections of the Brownian reference future kernel converge on every
measurable event to the conditioned entrance finite-dimensional law as the start decreases to
zero. -/
theorem brownianUpperConditionedReferenceFutureKernel_finite_projection_tendsto_entrance (hB : IsBrownianReal (fun t p => p t) B) {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) (ht : 0 < t) {offsets : Fin n → ℚ} (hoff : ∀ i, 0 < (offsets i : ℝ)) (hmono : StrictMono offsets) (hxs : ∀ k, 0 < xs k) :
    Tendsto
      (fun k => (brownianUpperConditionedReferenceFutureKernel B ν hν (xs k)).map
        (fun y i => y (offsets i)) A)
      atTop
      (𝓝 ((volume.withDensity (brownianEntranceFinitePDF ν n
        (brownianFirstHitElapsed n (fun i => Real.toNNReal (offsets i))))) A)) := by
  let ts (i : Fin n) := Real.toNNReal (offsets i)
  have hlimit := brownianDoobFinitePDF_measure_tendsto_entrance_event n hν hxlim hA hB hQ (brownianFirstHitElapsed_pos n ts (fun i => Real.toNNReal_pos.mpr (hoff i)) (by
      intro i j hij
      rw [← NNReal.coe_lt_coe,
        Real.coe_toNNReal _ (hoff i).le,
        Real.coe_toNNReal _ (hoff j).le]
      exact_mod_cast hmono hij)) hxs
  have heq k : (brownianUpperConditionedReferenceFutureKernel B ν hν ((xs k) : ℝ)).map (fun y i => y (offsets i)) = volume.withDensity (brownianDoobFinitePDF ν n (brownianFirstHitElapsed n fun i => Real.toNNReal (offsets i)) ((xs k) : ℝ)) := by
      classical
      let ts (i : Fin n) := Real.toNNReal (offsets i)
      let ds  := brownianFirstHitElapsed n ts
      have htsmono : StrictMono ts := by
        intro i j hij
        rw [← NNReal.coe_lt_coe,
          Real.coe_toNNReal _ (hoff i).le,
          Real.coe_toNNReal _ (hoff j).le]
        exact_mod_cast hmono hij
      have hds i : 0 < ds i := brownianFirstHitElapsed_pos n ts (by
                             intro i
                             exact Real.toNNReal_pos.mpr (hoff i)) htsmono i
      have htimes : brownianFirstHitTimes n ds = ts := by
        cases n with
        | zero => funext i; exact Fin.elim0 i
        | succ m => exact brownianFirstHitTimes_elapsed m htsmono.monotone
      have htimesReal : (fun i : Fin n => (brownianFirstHitTimes n ds i : ℝ)) =
          fun i => (offsets i : ℝ) := by
        funext i
        have hi := congrFun htimes i
        simpa [ts, Real.coe_toNNReal _ (hoff i).le] using
          congrArg (fun z : ℝ≥0 => (z : ℝ)) hi
      have hpdf y : brownianDoobFinitePDF ν n ds ((xs k) : ℝ) y =
            conditionedPositiveFutureVectorDensity ν
              (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ))
              (fun _ => ((xs k) : ℝ)) y := by
        have hchain := brownianDoobFinitePDF_eq_chain_from_elapsed ν ((xs k) : ℝ) hν 0 hds y
        have htranslate := conditionedPositiveTimeChainDensity_translate ν ((xs k) : ℝ) t 0 (fun i => (offsets i : ℝ)) y
        have hleft : (List.ofFn fun i : Fin n =>
            (0 : ℝ) + (brownianFirstHitTimes n ds i : ℝ)) =
              List.ofFn  fun i => (offsets i : ℝ)  := by
          simp_all
        rw [hleft] at hchain
        have htargetNonneg : 0 ≤ conditionedPositiveTimeChainDensity ν t ((xs k) : ℝ)
            (List.ofFn fun i : _ => t + (offsets i : ℝ)) (List.ofFn y) :=
          conditionedPositiveTimeChainDensity_nonneg hν.le _ _ (by simp)
        change _ =
          ENNReal.ofReal (max 0 (conditionedPositiveTimeChainDensity ν t ((xs k) : ℝ)
            ..))
        grind
      have hinput : Measurable  fun z : ℝ × (Fin n → ℝ) =>
          ( fun _ : Fin 1 => z.1 , z.2)  := by
        fun_prop
      have hD : Measurable  fun z : ℝ × _ =>
          conditionedPositiveFutureVectorDensity ν
            (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ))
            _ z.2  := (measurable_conditionedPositiveFutureVectorDensity (ν := ν) (fun _ : Fin 1 => t) _).comp hinput
      have hmeasure :
          volume.withDensity (brownianDoobFinitePDF ν n ds ((xs k) : ℝ)) =
            volume.withDensity (conditionedPositiveFutureVectorDensity ν
         (fun _ : Fin 1 => t) (fun i => t + (offsets i : ℝ)) fun _ => ((xs k) : ℝ)) := by
        congr 1
        grind
      apply Measure.ext
      intro A hA
      have hproj := brownianUpperConditionedReferenceFutureKernel_finite_projection  B ν _ hν (hxs k) hoff hmono hB ht hA
      exact (hproj.trans (by rw [Kernel.withDensity_apply _ hD (xs k), Kernel.const_apply])).trans (by grind)
  grind

omit hν hxlim hA

/-- The continuous, globally clamped radial reinsertion weight. On the local chart its
logarithmic radius is the actual logarithmic radius. -/
def originRadialReinsertionWeight
    (ρ γ : ℝ) (A : TwoSidedPath) (x : ℂ) : ℝ :=
  Real.exp (γ * A (clampedLogRadius ρ x) -
    γ * Q γ * |clampedLogRadius ρ x|)

include hρ in
/-- Radial reinsertion is jointly continuous in the path and the spatial point. -/
theorem continuous_originRadialReinsertionWeight :
    Continuous  fun p : TwoSidedPath × ℂ => originRadialReinsertionWeight ρ γ p.1 p.2  := by
  have hr : Continuous  fun p : TwoSidedPath × ℂ => clampedLogRadius ρ p.2  :=
    (continuous_clampedLogRadius hρ).comp continuous_snd
  exact ((continuous_const.mul (by fun_prop)).sub
    (continuous_const.mul hr.abs)).rexp

include hfc in
/-- Multiplication by the radial weight preserves the compact support of a test. -/
theorem hasCompactSupport_originRadialWeightedTest (A : TwoSidedPath) :
    HasCompactSupport  fun x => f x * originRadialReinsertionWeight ρ γ A x  :=
  hfc.mul_right

/-- A compact test multiplied by a radial path is a bounded continuous test. -/
def originRadialWeightedTest
    (ρ γ : ℝ) (hρ : 0 < ρ) (A : TwoSidedPath) (f : BoundedContinuousFunction ℂ ℝ)
    (hfc : HasCompactSupport (f : ℂ → ℝ)) : BoundedContinuousFunction ℂ ℝ := by
  let F : ℂ → ℝ := fun x => f x * originRadialReinsertionWeight ρ γ A x
  have hc : Continuous F := f.continuous.mul
    ((continuous_originRadialReinsertionWeight γ hρ).comp
      (continuous_const.prodMk continuous_id))
  have hb := hc.bounded_above_of_compact_support
    (hasCompactSupport_originRadialWeightedTest (ρ := ρ) γ f hfc A)
  exact BoundedContinuousFunction.ofNormedAddCommGroup F hc hb.choose hb.choose_spec

/-- The underlying weighted test is the literal product, independently of its chosen bound. -/
theorem originRadialWeightedTest_apply (A : TwoSidedPath) :
    originRadialWeightedTest ρ γ hρ A f hfc x =
      f x * originRadialReinsertionWeight ρ γ A x := rfl

/-- Weighted tests have no new support points. -/
theorem tsupport_originRadialWeightedTest_subset (A : TwoSidedPath) :
    tsupport (originRadialWeightedTest ρ γ hρ A f hfc) ⊆ tsupport f :=
  tsupport_mul_subset_left

/-- Joint integration of real tests against a measurable finite measure parameter. -/
theorem measurable_integral_finiteMeasure_parameter {β : Type*} [MeasurableSpace β] {F : V → β → ℝ} (hF : Measurable (Function.uncurry F)) (hI : ∀ v (μ : FiniteMeasure β), Integrable (F v) μ) :
    Measurable  fun p : V × FiniteMeasure β => ∫ x, F p.1 x ∂p.2  := by
  have hp := measurable_lintegral_finiteMeasure_parameter (ENNReal.measurable_ofReal.comp hF)
  have hn := measurable_lintegral_finiteMeasure_parameter (ENNReal.measurable_ofReal.comp hF.neg)
  rw [show (fun p : V × FiniteMeasure β => ∫ x, F p.1 x ∂(p.2 : Measure β)) =
      fun p => (∫⁻ x, ENNReal.ofReal _ ∂(p.2 : Measure β)).toReal -
        (∫⁻ x, ENNReal.ofReal _ ∂(p.2 : Measure β)).toReal by
      funext p
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (by fun_prop)]
  fun_prop

/-- A jointly measurable bounded test with fixed compact support integrates jointly
measurably against a random measure finite on that support. -/
theorem measurable_compact_parameter_integral {F : V → BoundedContinuousFunction ℂ ℝ} (hF : Measurable  fun p : V × ℂ => F p.1 p.2 ) {K : Set ℂ} (hK : IsCompact K) (hFK : ∀ v, tsupport (F v) ⊆ K) {N : E → Measure ℂ} (hN : Measurable N) (hNfin : ∀ ξ, N ξ K < ⊤) :
    Measurable  fun p : V × E => ∫ x, F p.1 x ∂N p.2  := by
  let T : E → FiniteMeasure ℂ := fun ξ =>
    ⟨(N ξ).restrict K, ⟨by simp_all⟩⟩
  have hm := (measurable_integral_finiteMeasure_parameter hF fun v μ => (F v).integrable (μ := (μ : Measure ℂ))).comp (measurable_fst.prodMk ((show Measurable T by
      apply Measurable.subtype_mk
      apply Measure.measurable_of_measurable_coe
      intro s hs
      have h := (Measure.measurable_coe (hs.inter hK.measurableSet)).comp hN
      measurability).comp measurable_snd))
  have heq v ξ :  ∫ x, F v x ∂ T ξ   = ∫ x, F v x ∂N ξ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    grind [image_eq_zero_of_notMem_tsupport]
  change Measurable  fun p : V × E => ∫ x, F p.1 x ∂(T p.2 : _)  at hm
  simpa only [heq] using hm

/-- The finite radial factor used when reinserting the circle cutoff into the lateral
cutoff. Its deterministic reference correction is the literal `-2 |log |x||`. -/
def originRadialCutoffReinsertionWeight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr}
    {Xc : Ω → ℂ → ℝ → ℝ} (hc : IsCircleAverage P X Xc)
    (ρ γ r : ℝ) (A : TwoSidedPath) (x : ℂ) : ℝ :=
  Real.exp (γ * (∫ z, A (clampedLogRadius ρ z) ∂circleMeasure x r) -
    γ ^ 2 / 2 * gaussianVariance P (originCircleRadialL2 hc ρ x r) -
    2 * |clampedLogRadius ρ x|)

include hρ in
/-- The clamped reinsertion weight equals the literal polar weight on its local chart. -/
theorem originRadialReinsertionWeight_chart_eq (A : TwoSidedPath) (hx : x ∈ originLateralChart ρ) :
    originRadialReinsertionWeight ρ γ A x =
      Real.exp (γ * A (-Real.log ‖x‖) - γ * Q γ * |Real.log ‖x‖|) := by
  rw [originRadialReinsertionWeight, clampedLogRadius_eq  x (by
      have h : 2 * ρ < _ := hx
      linarith), abs_neg]

theorem measurable_fixedLocallyFiniteTranslation :
    Measurable  fun μ  => locallyFiniteTranslation (t, μ)  := measurable_locallyFiniteTranslation.comp (measurable_const.prodMk measurable_id)

/-- A random measurable translation of one coordinate preserves a product law when every fixed
translation preserves the second marginal. -/
theorem product_randomTranslation_invariant {A : Type*} [MeasurableSpace A] (μA : Measure A) (μB : Measure (Measure ℝ)) [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] (hstat : ∀ t , μB.map (fun μ => locallyFiniteTranslation (t, μ)) = μB) {T : A → ℝ} (hT : Measurable T) :
    (μA.prod μB).map (fun z  =>
      (z.1, locallyFiniteTranslation (T z.1, z.2))) =
      μA.prod μB := by
  let G (z : A × Measure ℝ) := (z.1, locallyFiniteTranslation (T z.1, z.2))
  have hG : Measurable G := measurable_fst.prodMk
    (measurable_locallyFiniteTranslation.comp (by fun_prop))
  symm
  apply Measure.prod_eq
  intro S U hS hU
  rw [Measure.map_apply hG (hS.prod hU), Measure.prod_apply (hG (hS.prod hU))]
  have hsection a :
      μB ( Prod.mk a  ⁻¹' G ⁻¹'  S ×ˢ U ) =
        (S.indicator fun _ => μB U) a := by
    by_cases ha : a ∈ S
    · rw [show  Prod.mk a  ⁻¹' G ⁻¹'  S ×ˢ U  =
          (fun b  => locallyFiniteTranslation (T a, b)) ⁻¹' U by grind, ← Measure.map_apply (measurable_fixedLocallyFiniteTranslation (T a)) hU, hstat (T a), Set.indicator_of_mem ha]
    · have hsection_eq :  Prod.mk a  ⁻¹' G ⁻¹'  S ×ˢ U  = ∅ := by
        grind
      simp_all
  calc
    _ =
        ∫⁻ a, (S.indicator fun _ => μB U) a ∂μA := by
          grind
    _ = _ := Eq.trans (by rw [lintegral_indicator_const hS]) (by ring)

/-- Proof of the complete random-translation statement `DOZZ.lateralGMC_random_translation`:
independence replaces the input law by a product, while deterministic stationarity preserves the
second marginal in every section. -/
theorem lateralGMC_random_translation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Measure ℝ} (hZ : IsLateralGMCOf P γ Z) {D : Ω → BrownianPath} (hD : AEMeasurable D P) (hInd : IndepFun D Z P) (T : BrownianPath → ℝ) (hT : Measurable T) :
    AEMeasurable (fun ω => (Z ω).map (fun s => s + T (D ω))) P ∧
      P.map (fun ω => (Z ω).map (fun s => s + T (D ω))) = P.map Z ∧
      IndepFun D (fun ω => (Z ω).map (fun s => s + T (D ω))) P := by
  let Y (ω : Ω) := (Z ω).map fun s => s + T (D ω)
  let μD  := P.map D
  let μZ  := P.map Z
  have hZA  := hZ.2.2.2.1
  have hY : AEMeasurable Y P := (aemeasurable_congr (by
                              filter_upwards [hZ.2.2.2.2.1] with ω hloc
                              exact (locallyFiniteTranslation_eq_map _ _ (by
                                intro n
                                bound)).symm)).2 (measurable_locallyFiniteTranslation.comp_aemeasurable (by fun_prop))
  have  := hZ.2.2.1
  have  := (Measure.isProbabilityMeasure_map_iff hZA).2 inferInstance
  have hDZ  :=
    (indepFun_iff_map_prod_eq_prod_map_map hD hZA).1 hInd
  have hprod := product_randomTranslation_invariant μD μZ (fun t => (AEMeasurable.map_map_of_aemeasurable
                                                                      (measurable_fixedLocallyFiniteTranslation t).aemeasurable hZA).trans ((Measure.map_congr (by
                                                                  filter_upwards [hZ.2.2.2.2.1] with ω hfinite
                                                                  apply locallyFiniteTranslation_eq_map ..
                                                                  intro n
                                                                  bound)).trans (hZ.2.2.2.2.2.1 t))) hT
  let G (z : BrownianPath × Measure ℝ) := (z.1, locallyFiniteTranslation (T z.1, z.2))
  have hG  := measurable_fst.prodMk
    (measurable_locallyFiniteTranslation.comp ((hT.comp measurable_fst).prodMk measurable_snd))
  have hpairLaw : P.map (fun ω => (D ω, Y ω)) = _ := ((Measure.map_congr (Filter.EventuallyEq.prodMk Filter.EventuallyEq.rfl (by
                                                       filter_upwards [hZ.2.2.2.2.1] with ω hloc
                                                       exact (locallyFiniteTranslation_eq_map _ _ (by
                                                         intro n
                                                         bound)).symm))).trans (Eq.trans (by
                                                    symm
                                                    apply AEMeasurable.map_map_of_aemeasurable <;> fun_prop) (congrArg _ hDZ))).trans hprod
  have hYlaw : P.map Y = μZ := (Eq.trans (by
                     symm
                     exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hD.prodMk hY)) (congrArg _ hpairLaw)).trans (by simp)
  grind [indepFun_iff_map_prod_eq_prod_map_map]

end DOZZ.Proofs
