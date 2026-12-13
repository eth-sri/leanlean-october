module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EntranceSlabHorizon
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRestart
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionLower
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VelocityReturnAction
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitTimeCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedVisitMassCanonical
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedVisits
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensityArithmetic
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripIntervalBoundary
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsMollifier
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TerminalMomentBoundsKernel
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.MixtureDensityTransport
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open MeasureTheory

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)

section
open Set ProbabilityTheory HypoellipticAleksandrov
section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- Restricting starts and shortening the horizon can only decrease actual occupation. -/
theorem entranceSlab_greenMixture_le (H : FiniteIntervalUnion) (b T : ℝ)
    (hBT : b ≤ T) (mu : Measure Point) (D : Set Point) :
    enlargedVisitGreenKernel hH hLE hlam hLam A H b ∘ₘ mu.restrict D ≤
      enlargedVisitGreenKernel hH hLE hlam hLam A H T ∘ₘ mu := by
  let G := enlargedVisitGreenKernel hH hLE hlam hLam A H b
  let GT := enlargedVisitGreenKernel hH hLE hlam hLam A H T
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.bind_apply hB G.aemeasurable, Measure.bind_apply hB GT.aemeasurable]
  apply lintegral_mono' Measure.restrict_le_self
  intro p
  exact ((entranceSlab_greenKernel_horizon_le hH hLE hlam hLam A H b T hBT p).trans
    Measure.restrict_le_self) B


/-- An active Green kernel lives strictly between its starting time and its horizon. -/
theorem entranceSlab_greenKernel_ae_support (c : Clock) (J : Interval) (b : ℝ)
    (hJ : closure c.active ⊆ J.carrier) (p : Point) :
    ∀ᵐ q ∂enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b p,
      p.time < q.time ∧ q.time < b ∧ q.velocity 0 ∈ c.active := by
  classical
  rw [enlarged_activeUnion_eq c J hJ]
  change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet c.activeInterval.toFiniteUnion b then
    finiteUnionGreen hH hLE hlam hLam A c.activeInterval.toFiniteUnion b
      (enlargedVisitPole _ b ⟨p, hp⟩) else 0), _
  split
  · rename_i hp
    have hv : p.velocity 0 ∈ c.activeInterval.carrier := by
      simpa only [Interval.toFiniteUnion_carrier] using hp.2
    let e : StripPole c.activeInterval ⊤ := ⟨p, WithTop.coe_lt_top _, hv⟩
    change ∀ᵐ q ∂stripGreen hH hLE hlam hLam A c.activeInterval b
      (stripPoleFinite c.activeInterval e b hp.1), _
    rw [stripGreen_finite_restrict_infinite hH hLE hlam hLam A c.activeInterval e b hp.1]
    have hf := (stripGreen_infinite_ae_future_carrier
      hH hLE hlam hLam A c.activeInterval e).filter_mono
        (ae_mono (Measure.restrict_le_self (s := {q | q.time < b})))
    have ht : ∀ᵐ q ∂(stripGreen hH hLE hlam hLam A c.activeInterval ⊤ e).restrict
        {q | q.time < b}, q.time < b :=
      ae_restrict_mem (isOpen_lt continuous_time continuous_const).measurableSet
    filter_upwards [hf, ht] with q hq hqt
    exact ⟨hq.1, hqt, hq.2⟩
  · simp only [ae_zero, Filter.eventually_bot]

/-- New starts in `(a,b]` produce occupation only in that same physical slab and active band. -/
theorem entranceSlab_greenMixture_ae_support (c : Clock) (J : Interval) (a b : ℝ)
    (hJ : closure c.active ⊆ J.carrier) (mu : Measure Point) :
    ∀ᵐ q ∂(enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b ∘ₘ
      mu.restrict {p | p.time ∈ Ioc a b}),
      q.time ∈ Ioc a b ∧ q.velocity 0 ∈ c.active := by
  apply Measure.ae_comp_of_ae_ae
    ((measurableSet_Ioc.preimage continuous_time.measurable).inter
      (isOpen_Ioo.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable))
  filter_upwards [ae_restrict_mem
    (measurableSet_Ioc.preimage continuous_time.measurable)] with p hp
  exact (entranceSlab_greenKernel_ae_support hH hLE hlam hLam A c J b hJ p).mono
    fun q hq => ⟨⟨hp.1.trans hq.1, hq.2.1.le⟩, hq.2.2⟩

/-- Localized active occupation is bounded by the same slab of the actual full occupation. -/
theorem entranceSlab_greenMixture_le_restrict (c : Clock) (J : Interval) (a b T : ℝ)
    (hBT : b ≤ T) (hJ : closure c.active ⊆ J.carrier) (mu : Measure Point) :
    enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b ∘ₘ
      mu.restrict {p | p.time ∈ Ioc a b} ≤
      (enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ mu).restrict
        {q | q.time ∈ Ioc a b ∧ q.velocity 0 ∈ c.active} := by
  have hle := Measure.restrict_mono (subset_refl
    {q : Point | q.time ∈ Ioc a b ∧ q.velocity 0 ∈ c.active})
      (entranceSlab_greenMixture_le hH hLE hlam hLam A (visitActiveUnion c J) b T hBT
        mu {p | p.time ∈ Ioc a b})
  have heq :=
    Measure.restrict_eq_self_of_ae_mem
      (entranceSlab_greenMixture_ae_support hH hLE hlam hLam A c J a b hJ mu)
  exact heq.symm.le.trans hle

/-- Every finite canonical sum of new-start occupations inherits full-space slab domination. -/
theorem entranceSlab_partial_occupation_le_fullspace (c : Clock) (J : Interval) (T a b : ℝ)
    (hT : 0 < T) (hbT : b ≤ T) (hJ : closure c.active ⊆ J.carrier)
    (P : Point) (hv : P.velocity 0 ∈ J.carrier) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) (P.time + b) ∘ₘ
        (enlargedVisitEntrance hH hLE hlam hLam A c J P.time (P.time + T) P n).restrict
          {p | p.time ∈ Ioc (P.time + a) (P.time + b)}) ≤
      (enlargedFullSpaceOccupation hH hLE hlam hLam A P T).restrict
        {q | q.time ∈ Ioc (P.time + a) (P.time + b) ∧ q.velocity 0 ∈ c.active} := by
  let S : Set Point :=
    {q | q.time ∈ Ioc (P.time + a) (P.time + b) ∧ q.velocity 0 ∈ c.active}
  let gm := enlargedActivePiece hH hLE hlam hLam A c J P.time (P.time + T) P
  have he : ∀ N : ℕ, (∑ n ∈ Finset.range N, (gm n).restrict S) =
      (∑ n ∈ Finset.range N, gm n).restrict S := by
    intro N
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Measure.restrict_zero]
    | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Measure.restrict_add, ih]
  have hle := Finset.sum_le_sum (s := Finset.range N) (fun n _ =>
    entranceSlab_greenMixture_le_restrict hH hLE hlam hLam A c J
      (P.time + a) (P.time + b) (P.time + T) (by linarith only [hbT]) hJ
      (enlargedVisitEntrance hH hLE hlam hLam A c J P.time (P.time + T) P n))
  exact hle.trans ((he N).le.trans (Measure.restrict_mono (subset_refl S)
    (enlarged_active_occupation_le_fullspace hH hLE hlam hLam A c J T hT P hv N)))
end

end

section
open Set ProbabilityTheory HypoellipticAleksandrov
open scoped ENNReal
/-- Full-space terminal measures are finite in physical spacetime. -/
instance entranceSlab_fullSpaceTerminal_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (P : Point) (b : ℝ) :
    IsFiniteMeasure (enlargedFullSpaceTerminal hH hLE hlam hLam A P b) := by
  exact ⟨(enlargedFullSpaceTerminal_mass_le_one hH hLE hlam hLam A P b).trans_lt
    ENNReal.one_lt_top⟩

/-- Full-space occupation on a finite observation window is a finite physical measure. -/
instance entranceSlab_fullSpaceOccupation_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (P : Point) (T : ℝ) :
    IsFiniteMeasure (enlargedFullSpaceOccupation hH hLE hlam hLam A P T) := by
  unfold enlargedFullSpaceOccupation
  infer_instance

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock)

/-- Reinserting physical time does not change the active-velocity terminal probability. -/
theorem entranceSlab_fullSpaceTerminal_active (P : Point) (b : ℝ) :
    enlargedFullSpaceTerminal hH hLE hlam hLam A P (P.time + b)
      {q | q.velocity 0 ∈ c.active} =
      kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (Real.toNNReal b)
        (P.position 0, P.velocity 0) {z | z.2 ∈ c.active} := by
  have hB : MeasurableSet {q : Point | q.velocity 0 ∈ c.active} :=
    isOpen_Ioo.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable
  have he := Measure.map_apply
    (μ := kernelXV (fullSpaceEvolution hH hLE hlam hLam A)
      (Real.toNNReal (P.time + b - P.time)) (P.position 0, P.velocity 0))
    (enlargedTerminalPoint_measurable (P.time + b)) hB
  have ht : P.time + b - P.time = b := by ring
  rw [ht] at he
  unfold enlargedFullSpaceTerminal
  rwa [ht]

/-- Physical time-slab occupation is exactly the elapsed active-band kernel integral. -/
theorem entranceSlab_fullSpaceOccupation_active (P : Point) (T a b : ℝ)
    (ha : 0 ≤ a) (hbT : b ≤ T) :
    enlargedFullSpaceOccupation hH hLE hlam hLam A P T
      {q | q.time ∈ Ioc (P.time + a) (P.time + b) ∧ q.velocity 0 ∈ c.active} =
      ∫⁻ t in Ioc a b,
        kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (Real.toNNReal t)
          (P.position 0, P.velocity 0) {z | z.2 ∈ c.active} := by
  let B : Set Point :=
    {q | q.time ∈ Ioc (P.time + a) (P.time + b) ∧ q.velocity 0 ∈ c.active}
  let V : Set Z := {z | z.2 ∈ c.active}
  have hB : MeasurableSet B :=
    (measurableSet_Ioc.preimage continuous_time.measurable).inter
      (isOpen_Ioo.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable)
  have hV : MeasurableSet V := isOpen_Ioo.measurableSet.preimage measurable_snd
  let K := fun t : ℝ => kernelXV (fullSpaceEvolution hH hLE hlam hLam A)
    (Real.toNNReal t) (P.position 0, P.velocity 0)
  have hi (t : ℝ) : (∫⁻ z, B.indicator 1
      (enlargedTerminalPoint (P.time + t) z) ∂K t) =
      (Ioc a b).indicator (fun t => K t V) t := by
    have ht : P.time + t ∈ Ioc (P.time + a) (P.time + b) ↔ t ∈ Ioc a b := by
      simp
    by_cases h : t ∈ Ioc a b
    · have htime := ht.mpr h
      rw [indicator_of_mem h]
      have he : (fun z => B.indicator (1 : Point → ℝ≥0∞)
          (enlargedTerminalPoint (P.time + t) z)) = V.indicator 1 := by
        funext z
        have hm : enlargedTerminalPoint (P.time + t) z ∈ B ↔ z ∈ V :=
          and_iff_right htime
        by_cases hz : z ∈ V
        · rw [indicator_of_mem (hm.mpr hz), indicator_of_mem hz]
          rfl
        · rw [indicator_of_notMem (mt hm.mp hz), indicator_of_notMem hz]
      rw [he, lintegral_indicator_one hV]
    · have htime := mt ht.mp h
      rw [indicator_of_notMem h]
      have he : (fun z => B.indicator (1 : Point → ℝ≥0∞)
          (enlargedTerminalPoint (P.time + t) z)) = 0 := by
        funext z
        have hm : enlargedTerminalPoint (P.time + t) z ∉ B := fun hp =>
          htime hp.1
        rw [indicator_of_notMem hm]
        rfl
      rw [he, lintegral_zero_fun]
  change enlargedFullSpaceOccupation hH hLE hlam hLam A P T B =
    ∫⁻ t in Ioc a b, K t V
  calc
    _ = ∫⁻ q, B.indicator 1 q
        ∂enlargedFullSpaceOccupation hH hLE hlam hLam A P T :=
      (lintegral_indicator_one hB).symm
    _ = ∫⁻ t in Ioc 0 T, ∫⁻ z, B.indicator 1
        (enlargedTerminalPoint (P.time + t) z) ∂K t :=
      enlargedFullSpaceOccupation_lintegral hH hLE hlam hLam A P T
        (B.indicator 1) (measurable_const.indicator hB)
    _ = ∫⁻ t in Ioc 0 T, (Ioc a b).indicator (fun t => K t V) t :=
      lintegral_congr hi
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (show Ioc a b ⊆ Ioc 0 T from
          fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans hbT⟩)]

/-- The real physical slab mass is exactly the source active-velocity action integral. -/
theorem entranceSlab_fullSpaceOccupation_active_real (P : Point) (T a b : ℝ)
    (ha : 0 ≤ a) (hbT : b ≤ T) :
    (enlargedFullSpaceOccupation hH hLE hlam hLam A P T
      {q | q.time ∈ Ioc (P.time + a) (P.time + b) ∧ q.velocity 0 ∈ c.active}).toReal =
      ∫ t in Ioc a b,
        S hH hLE hlam hLam A t (activeVelocityDatum c) (P.position 0, P.velocity 0) := by
  let E := fullSpaceEvolution hH hLE hlam hLam A
  let z : Z := (P.position 0, P.velocity 0)
  let B : Set Z := {w | w.2 ∈ c.active}
  let f := fun t : ℝ => kernelXV E (Real.toNNReal t) z B
  have hf : Measurable f :=
    (physicalElapsedKernel E z).measurable_coe (isOpen_Ioo.measurableSet.preimage measurable_snd)
  have hfinite (t : ℝ) : f t < ⊤ :=
    ((measure_mono (subset_univ B)).trans (kernelXV_mass_le_one E (Real.toNNReal t) z)).trans_lt
      ENNReal.one_lt_top
  have hi : (∫ t in Ioc a b, (f t).toReal) = (∫⁻ t in Ioc a b, f t).toReal :=
    integral_toReal hf.aemeasurable (Filter.Eventually.of_forall hfinite)
  have hS : (∫ t in Ioc a b,
      S hH hLE hlam hLam A t (activeVelocityDatum c) z) = ∫ t in Ioc a b, (f t).toReal := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact activeVelocityDatum_action_eq hH hLE hlam hLam A c t (ha.trans ht.1.le) z
  have he := congrArg ENNReal.toReal
    (entranceSlab_fullSpaceOccupation_active hH hLE hlam hLam A c P T a b ha hbT)
  exact he.trans (hi.symm.trans hS.symm)

/-- The actual source active-band action is integrable on every nonnegative finite slab. -/
theorem entranceSlab_activeAction_integrableOn (z : Z) (a b : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun t => S hH hLE hlam hLam A t (activeVelocityDatum c) z) (Ioc a b) := by
  let E := fullSpaceEvolution hH hLE hlam hLam A
  let B : Set Z := {w | w.2 ∈ c.active}
  have hm : Measurable (fun t : ℝ => kernelXV E (Real.toNNReal t) z B) :=
    (physicalElapsedKernel E z).measurable_coe (isOpen_Ioo.measurableSet.preimage measurable_snd)
  have hi : IntegrableOn (fun t => (kernelXV E (Real.toNNReal t) z B).toReal)
      (Ioc a b) := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) hm.ennreal_toReal.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (subset_univ B)).trans (kernelXV_mass_le_one E (Real.toNNReal t) z))
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (activeVelocityDatum_action_eq hH hLE hlam hLam A c t (ha.trans ht.1.le) z).symm

/-- The real finite occupation sum is bounded by the literal source active-band integral. -/
theorem entranceSlab_partial_occupation_mass_le (J : Interval) (T a b : ℝ)
    (hT : 0 < T) (ha : 0 ≤ a) (hbT : b ≤ T) (hJ : closure c.active ⊆ J.carrier)
    (P : Point) (hv : P.velocity 0 ∈ J.carrier) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      ((enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) (P.time + b) ∘ₘ
        (enlargedVisitEntrance hH hLE hlam hLam A c J P.time (P.time + T) P n).restrict
          {p | p.time ∈ Ioc (P.time + a) (P.time + b)}) univ).toReal) ≤
      ∫ t in Ioc a b,
        S hH hLE hlam hLam A t (activeVelocityDatum c) (P.position 0, P.velocity 0) := by
  let gm := fun n => enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J)
    (P.time + b) ∘ₘ
      (enlargedVisitEntrance hH hLE hlam hLam A c J P.time (P.time + T) P n).restrict
        {p | p.time ∈ Ioc (P.time + a) (P.time + b)}
  have : ∀ n, IsFiniteMeasure (gm n) := fun n =>
    entranceSlabGreen_isFiniteMeasure hH hLE hlam hLam A c J (P.time + a) (P.time + b) _
      ((ae_restrict_mem (measurableSet_Ioc.preimage continuous_time.measurable)).mono
        fun _ hp => hp.1.le)
  have hm := entranceSlab_partial_occupation_le_fullspace
    hH hLE hlam hLam A c J T a b hT hbT hJ P hv N
  have hr := ENNReal.toReal_mono (measure_ne_top _ univ) (hm univ)
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    entranceSlab_fullSpaceOccupation_active_real hH hLE hlam hLam A c P T a b ha hbT] at hr
  rw [visit_partial_real_mass gm N univ MeasurableSet.univ] at hr
  exact hr
end

end

section
open Set ProbabilityTheory HypoellipticAleksandrov
/-- Deleting starts outside a slab preserves the full-space active terminal bound. -/
theorem entranceSlab_partial_terminal_mass_le
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T a b : ℝ)
    (hT : 0 < T) (hb : 0 ≤ b) (hbT : b ≤ T) (hJ : closure c.active ⊆ J.carrier)
    (P : Point) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      (((enlargedVisitEntrance hH hLE hlam hLam A c J P.time (P.time + T) P n).restrict
        {p | p.time ∈ Ioc (P.time + a) (P.time + b)}).bind
          (enlargedActiveTerminalFamily hH hLE hlam hLam A c J (P.time + b))
            {q | q.velocity 0 ∈ c.active}).toReal) ≤
      S hH hLE hlam hLam A b (activeVelocityDatum c) (P.position 0, P.velocity 0) := by
  let gamma := enlargedVisitEntrance hH hLE hlam hLam A c J P.time (P.time + T) P
  let F := enlargedActiveTerminalFamily hH hLE hlam hLam A c J (P.time + b)
  let D : Set Point := {p | p.time ∈ Ioc (P.time + a) (P.time + b)}
  let B : Set Point := {q | q.velocity 0 ∈ c.active}
  let tm := fun n => ((gamma n).restrict D).bind F
  have hB : MeasurableSet B := isOpen_Ioo.measurableSet.preimage
    ((continuous_apply 0).comp continuous_velocity).measurable
  have hm : (∑ n ∈ Finset.range N, tm n) ≤
      enlargedFullSpaceTerminal hH hLE hlam hLam A P (P.time + b) := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, (gamma n).bind F :=
        Finset.sum_le_sum fun n _ => entranceSlabTerminal_restrict_bind_le
          hH hLE hlam hLam A c J (P.time + b) (gamma n) D
      _ ≤ _ := enlarged_active_terminal_le_fullspace hH hLE hlam hLam A c J
        P.time (P.time + T) P le_rfl (by linarith) hJ N (P.time + b)
          (by linarith) (by linarith)
  have hr := ENNReal.toReal_mono
    (measure_ne_top (enlargedFullSpaceTerminal hH hLE hlam hLam A P (P.time + b)) B)
    (hm B)
  rw [visit_partial_real_mass tm N B hB] at hr
  have he := entranceSlab_fullSpaceTerminal_active hH hLE hlam hLam A c P b
  rw [he] at hr
  exact hr.trans_eq (activeVelocityDatum_action_eq hH hLE hlam hLam A c b hb
    (P.position 0, P.velocity 0)).symm
end

section
open Set HypoellipticAleksandrov
section
variable (Z₀ : Point) (R : ℝ)

/-- The source's single clock, with centre v₀ and radius 4R. -/
def farVelocityClock (hR : 0 < R)
    (hfar : 8 * R < |Z₀.velocity 0|) : Clock where
  vbar := Z₀.velocity 0
  r := 4 * R
  nonzero := by intro h; rw [h, abs_zero] at hfar; linarith
  positive := by positivity
  radius := by linarith

/-- The cylinder velocity interval is contained in the single clock's active interval. -/
theorem farVelocityClock_contains (hR : 0 < R)
    (hfar : 8 * R < |Z₀.velocity 0|) :
    (capacityCylinderInterval Z₀ R hR).carrier ⊆
      (farVelocityClock Z₀ R hR hfar).active := by
  intro v hv
  change Z₀.velocity 0 - R < v ∧ v < Z₀.velocity 0 + R at hv
  change Z₀.velocity 0 - 3 * (4 * R) / 4 < v ∧
    v < Z₀.velocity 0 + 3 * (4 * R) / 4
  constructor <;> linarith [hv.1, hv.2]

end

/-- The source far-velocity density estimate, conditional only on p:pushforward. -/
theorem cylinder_density_far (hpush : PushforwardStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (q : ℝ) (hq : 1 < q ∧ q < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point)
      (hP : P ∈ forwardCylinder Z₀ R hR),
      8 * R < |Z₀.velocity 0| →
      ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
        (stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
            (forwardCylinder Z₀ R hR) =
          (volume.restrict (forwardCylinder Z₀ R hR)).withDensity
            (fun z => ENNReal.ofReal (G z)) ∧
        MemLp G (ENNReal.ofReal q) (volume.restrict (forwardCylinder Z₀ R hR)) ∧
        (eLpNorm G (ENNReal.ofReal q)
          (volume.restrict (forwardCylinder Z₀ R hR))).toReal ≤ C * R ^ (6 / q - 4) := by
  obtain ⟨C, hC, hc⟩ := (hpush hH hLE lam Lam hlam hLam).2 q hq
  refine ⟨C * (4 : ℝ) ^ (6 / q - 4), by positivity, ?_⟩
  intro A Z₀ R hR P hP hfar
  let c := farVelocityClock Z₀ R hR hfar
  have hsub := farVelocityClock_contains Z₀ R hR hfar
  let e := capacityCylinderPole Z₀ P R hR hP
  have he := hsub e.2.2
  obtain ⟨f, hfm, hf0, hfd, hfp, hfn⟩ := hc A c P he
  have hm := stripGreen_mono hH hLE hlam hLam A
    (capacityCylinderInterval Z₀ R hR) c.activeInterval hsub
    (Z₀.time + R ^ 2) ⊤ le_top e
  have hep : stripEnlargePole (capacityCylinderInterval Z₀ R hR) c.activeInterval hsub
      (Z₀.time + R ^ 2) ⊤ le_top e = densityClockPole c P he := Subtype.ext rfl
  rw [hep, hfd] at hm
  have hD : MeasurableSet (densityClockStrip c P) :=
    (isOpen_Ioi.preimage continuous_time).measurableSet.inter
      (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity)).measurableSet
  have := density_volume_sigmaFinite
  obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ := density_restrict_of_le_withDensity volume
    (stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z₀ R hR)
      (Z₀.time + R ^ 2) e) (densityClockStrip c P) (forwardCylinder Z₀ R hR)
    hD (isOpen_forwardCylinder Z₀ R hR).measurableSet f hfm hf0
    (ENNReal.ofReal q) hfp hm
  refine ⟨g, hgm, hg0, hgd, hgp, ?_⟩
  have hn := (ENNReal.toReal_mono hfp.ne hgn).trans hfn
  have hr : c.r ^ (6 / q - 4) = (4 : ℝ) ^ (6 / q - 4) * R ^ (6 / q - 4) :=
    Real.mul_rpow (by norm_num) hR.le
  rw [hr] at hn
  simpa only [mul_assoc] using hn
end

section
open Set
/-- The exact improved density statement follows from the band and clock propositions. -/
theorem below_four_density_of_band (hband : BelowFourBandStatement)
    (hpush : PushforwardStatement) : BelowFourDensityStatement := by
  intro hH hLE lam Lam hlam hLam alpha q ha hq
  have hx := belowFour_exponent_range lam Lam hlam hLam alpha q ha hq
  obtain ⟨Cn, hCn, hn⟩ := below_four_near_velocity_density
    hband hH hLE lam Lam hlam hLam alpha q ha hq
  obtain ⟨Cf, hCf, hf⟩ := cylinder_density_far
    hpush hH hLE lam Lam hlam hLam q ⟨hq.1, hx.2.1⟩
  refine ⟨max Cn Cf, hCn.trans_le (le_max_left _ _), ?_⟩
  intro A Z₀ R hR P hP
  have hr : 0 ≤ R ^ (6 / q - 4) := Real.rpow_nonneg hR.le _
  by_cases hnear : |Z₀.velocity 0| ≤ 8 * R
  · obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ := hn A Z₀ R hR P hP hnear
    exact ⟨g, hgm, hg0, hgd, hgp,
      hgn.trans (mul_le_mul_of_nonneg_right (le_max_left Cn Cf) hr)⟩
  · obtain ⟨g, hgm, hg0, hgd, hgp, hgn⟩ := hf A Z₀ R hR P hP (lt_of_not_ge hnear)
    exact ⟨g, hgm, hg0, hgd, hgp,
      hgn.trans (mul_le_mul_of_nonneg_right (le_max_right Cn Cf) hr)⟩
end

section
open Set HypoellipticAleksandrov ProbabilityTheory
open scoped ENNReal
section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock)

/-- The all-time active Green kernel is uniformly finite by the quadratic occupation bound. -/
theorem mixtureActiveGreenKernel_isFiniteKernel :
    IsFiniteKernel (enlargedActiveGreenKernel hH hLE hlam hLam A c) := by
  classical
  refine ⟨ENNReal.ofReal (activeHalfMassTime lam c / 2), ENNReal.ofReal_lt_top, ?_⟩
  intro e
  change (if he : e.velocity 0 ∈ c.active then
    stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e he)
      else 0) univ ≤ _
  split
  · rename_i he
    exact (stripGreen_quadratic_mass hH hLE hlam hLam A c.activeInterval ⊤
      (densityClockPole c e he)).trans
        (ENNReal.ofReal_le_ofReal (active_quadratic_occupation_le hlam c (e.velocity 0)))
  · exact zero_le

/-- A finite starting measure gives a finite all-time Green mixture. -/
theorem enlargedActiveGreen_isFiniteMeasure (nu : Measure Point) [IsFiniteMeasure nu] :
    IsFiniteMeasure (enlargedActiveGreen hH hLE hlam hLam A c nu) := by
  unfold enlargedActiveGreen
  have := mixtureActiveGreenKernel_isFiniteKernel hH hLE hlam hLam A c
  infer_instance
end

end

section
open Set HypoellipticAleksandrov ProbabilityTheory SectionTwo
open scoped ENNReal
/-- The one-pole density estimate bounds every positive bounded conjugate test uniformly. -/
theorem mixture_density_conjugate_tests
    (q p : ℝ) (hpq : q.HolderConjugate p) (hq2 : q < (3 : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (nu : Measure Point) [IsFiniteMeasure nu] (f : BoundedBorel Point),
      MemLp f (ENNReal.ofReal p) volume → (∀ z, 0 ≤ f z) →
      (∫ z, f z ∂enlargedActiveGreen hH hLE hlam hLam A c nu) ≤
        C * c.r ^ (6 / q - 4) * (eLpNorm f (ENNReal.ofReal p) volume).toReal *
          (nu univ).toReal := by
  obtain ⟨C, hC, hc⟩ := one_sign_pole_density hH hLE hlam hLam q hpq.lt hq2
  refine ⟨C, hC, ?_⟩
  intro A c nu _ f hfp hfn
  classical
  let K := enlargedActiveGreenKernel hH hLE hlam hLam A c
  let L := C * c.r ^ (6 / q - 4) * (eLpNorm f (ENNReal.ofReal p) volume).toReal
  have hL : 0 ≤ L := mul_nonneg
    (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _)) ENNReal.toReal_nonneg
  have : IsFiniteKernel K := mixtureActiveGreenKernel_isFiniteKernel hH hLE hlam hLam A c
  have hpoint : ∀ e, (∫ z, f z ∂K e) ≤ L := by
    intro e
    by_cases he : e.velocity 0 ∈ c.active
    · obtain ⟨g, hgm, hgn, hgd, hgb, _⟩ := hc A c e he
      have hgp :=
        hgb.trans_lt ENNReal.ofReal_lt_top
      have hgr :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgb).trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _)))
      have htest := abp_potential_holder volume _ g f hpq hgm hgn
        (Filter.Eventually.of_forall hfn) hgd hgp hfp hgr
      change (∫ z, f z ∂(if hv : e.velocity 0 ∈ c.active then
        stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e hv)
          else 0)) ≤ L
      rw [dite_eq_left he]
      exact htest
    · change (∫ z, f z ∂(if hv : e.velocity 0 ∈ c.active then
        stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e hv)
          else 0)) ≤ L
      rw [dite_eq_right he, integral_zero_measure]
      exact hL
  have hfi : Integrable f (K ∘ₘ nu) := boundedBorel_integrable f _
  have hi : Integrable (fun e => ∫ z, f z ∂K e) nu := by
    rw [Measure.comp_eq_comp_const_apply] at hfi
    simpa only [Kernel.const_apply] using hfi.integral_comp
  have hm := integral_mono hi (integrable_const (μ := nu) L) hpoint
  have heq := nested_integral_bind nu K K.measurable f hfi
  change (∫ z, f z ∂K ∘ₘ nu) ≤ L * (nu univ).toReal
  rw [heq]
  simpa only [integral_const, smul_eq_mul, Measure.real, mul_comm] using hm
end

section
open scoped ENNReal
/-- Integrating the actual one-pole Green family preserves its uniform Lq estimate. -/
theorem enlargedActiveGreen_density
    (q : ℝ) (hq : 1 < q) (hq2 : q < (3 : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (nu : Measure Point) [IsFiniteMeasure nu],
      ∃ g : Point → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
        enlargedActiveGreen hH hLE hlam hLam A c nu =
          volume.withDensity (fun x => ENNReal.ofReal (g x)) ∧
        MemLp g (ENNReal.ofReal q) volume ∧
        (eLpNorm g (ENNReal.ofReal q) volume).toReal ≤
          C * c.r ^ (6 / q - 4) * (nu Set.univ).toReal := by
  have hpq :=
    (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  obtain ⟨C, hC, ht⟩ :=
    mixture_density_conjugate_tests hH hLE hlam hLam q _ hpq hq2
  refine ⟨C, hC, ?_⟩
  intro A c nu _
  let mu := enlargedActiveGreen hH hLE hlam hLam A c nu
  have : IsFiniteMeasure mu := enlargedActiveGreen_isFiniteMeasure hH hLE hlam hLam A c nu
  apply mixture_point_density_of_tests mu q
    (C * c.r ^ (6 / q - 4) * (nu Set.univ).toReal) hq
    (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _))
      ENNReal.toReal_nonneg)
  intro f hfp hfn
  simpa only [mul_assoc, mul_comm, mul_left_comm] using ht A c nu f hfp hfn
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
