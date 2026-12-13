module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ScalarBorelInnerErrorLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.Assembly
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Uniqueness
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelEvolution
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnTimeMeasure
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval)

section
open Set MeasureTheory HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
/-- The literal interval in the one-dimensional diffused coordinate. -/
def intervalDomain (H : Interval) : Set (Vec 1) :=
  oneDimensionalAxisBox H.lo H.hi

/-- A nonempty bounded velocity interval is an admissible evolution domain. -/
theorem intervalDomain_admissible (H : Interval) :
    IsAdmissibleEvolutionDomain (intervalDomain H) :=
  Or.inr (Or.inr ⟨rfl, H.lo, H.hi, H.ordered, rfl⟩)

/-- The literal interval domain is Borel. -/
theorem intervalDomain_measurable (H : Interval) : MeasurableSet (intervalDomain H) :=
  measurableSet_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)

/-- A pair of operator and kernel families on the stationary interval. -/
abbrev StripEvolution (H : Interval) :=
  TerminalOperatorFamily (intervalDomain H) (fun _ => 0) ×
    MovingFiberKernel (intervalDomain H) (fun _ => 0)

/-- The autonomous realization, with the physical position and velocity correctly exchanged. -/
def IsStripEvolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval)
    (E : StripEvolution H) : Prop :=
  RealizesTerminalEvolution (intervalDomain H) (fun _ => 0) (intervalDomain_measurable H)
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2

/-- The autonomous killed evolution is supplied by the full-coefficient existence theorem. -/
theorem autonomous_evolution_instance
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) :
    ∃ E : StripEvolution H, IsStripEvolution A H E := by
  obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, -, -⟩ :=
    exists_terminalEvolution_of_classical hLE hH 1 (by omega) lam Lam 1 1
      hlam hLam one_pos le_rfl (intervalDomain H) (fun _ => 0)
      (evolutionCoefficient A.a) (identityDrift 1) (intervalDomain_admissible H)
      (zeroCurve_piecewiseC1 1) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift_smooth 1) (identityDrift_bounds 1).1 (identityDrift_bounds 1).2
  exact ⟨(S, K), hc, hi, he, hcomp⟩

/-- Uniqueness holds for every realizing pair, rather than for a selected construction. -/
theorem stripEvolution_unique {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (H : Interval) (E E' : StripEvolution H)
    (hE : IsStripEvolution A H E) (hE' : IsStripEvolution A H E') : E = E' := by
  obtain ⟨hS, hK⟩ := terminalEvolution_unique (intervalDomain H) (fun _ => 0)
    (intervalDomain_admissible H) (evolutionCoefficient A.a) (identityDrift 1)
    E.1 E'.1 E.2 E'.2 hE hE'
  exact Prod.ext hS hK

/-- Existence and uniqueness precede the definition of a canonical killed family. -/
theorem existsUnique_stripEvolution
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) :
    ∃! E : StripEvolution H, IsStripEvolution A H E := by
  obtain ⟨E, hE⟩ := autonomous_evolution_instance hH hLE hlam hLam A H
  exact ⟨E, hE, fun E' hE' => stripEvolution_unique A H E' E hE' hE⟩

/-- The canonical pair is chosen solely from its proved unique characterization. -/
def stripEvolution
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) : StripEvolution H :=
  (existsUnique_stripEvolution hH hLE hlam hLam A H).exists.choose

/-- The canonical pair realizes precisely the autonomous operator on the interval. -/
theorem stripEvolution_spec :
    IsStripEvolution A H (stripEvolution hH hLE hlam hLam A H) :=
  (existsUnique_stripEvolution hH hLE hlam hLam A H).exists.choose_spec
end

section
open Set MeasureTheory HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal
/-- A valid physical pole; no value is assigned to an invalid source point. -/
abbrev StripPole (H : Interval) (T : WithTop ℝ) :=
  {e : Point // (e.time : WithTop ℝ) < T ∧ e.velocity 0 ∈ H.carrier}

/-- The elapsed horizon of a valid pole. -/
def stripHorizon (T : WithTop ℝ) (s : ℝ) : ℝ≥0∞ :=
  match T with
  | ⊤ => ⊤
  | (t : ℝ) => ENNReal.ofReal (t - s)

section
variable (H : Interval) (T : WithTop ℝ) (e : StripPole H T)

/-- Valid poles have strictly positive elapsed horizons. -/
theorem stripHorizon_pos :
    0 < stripHorizon T e.1.time := by
  cases T with
  | top => exact ENNReal.zero_lt_top
  | coe t =>
    apply ENNReal.ofReal_pos.mpr
    exact sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)

/-- The pole's native state, with physical velocity first. -/
def stripPoleState :
    EvolutionState (intervalDomain H) (fun _ => 0) e.1.time :=
  ⟨(e.1.velocity, e.1.position), by
    refine ⟨?_, mem_univ _⟩
    apply mem_translateSet_iff_sub_mem.mpr
    simpa only [sub_zero, intervalDomain, mem_oneDimensionalAxisBox_iff,
      Interval.carrier, mem_Ioo, vecOneCoordinate] using e.2.2⟩

end

/-- Restore absolute time and physical position-velocity order. -/
def elapsedPhysicalPoint (s : ℝ) {R : ℝ≥0∞}
    (q : ElapsedTime R × EvolutionAmbientState 1) : Point :=
  ⟨s + q.1.1, q.2.2, q.2.1⟩

/-- The elapsed-to-physical coordinate map is Borel. -/
theorem measurable_elapsedPhysicalPoint (s : ℝ) (R : ℝ≥0∞) :
    Measurable (elapsedPhysicalPoint s (R := R)) := by
  exact (KineticPoint.measurable_equivProd_symm 1).comp
    ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)))

/-- The physical Green measure of a supplied killed kernel, uniquely fixed by its action. -/
def stripGreenOfKernel (H : Interval) (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : WithTop ℝ) (e : StripPole H T) : Measure Point :=
  (greenMeasure K e.1.time (stripHorizon T e.1.time) (stripHorizon_pos H T e)
    (Measure.dirac (stripPoleState H T e))).map (elapsedPhysicalPoint e.1.time)

/-- The canonical autonomous Green measure uses the unique autonomous evolution. -/
def stripGreen
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ)
    (e : StripPole H T) : Measure Point :=
  stripGreenOfKernel H (stripEvolution hH hLE hlam hLam A H).2 T e

section
variable (H : Interval) (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : WithTop ℝ) (e : StripPole H T)
include K e

/-- The physical Green action, stated with positive elapsed times and absolute-time points. -/
def IsStripGreen (Γ : Measure Point) : Prop :=
  ∀ F : Point → ℝ≥0∞, Measurable F →
    (∫⁻ p, F p ∂Γ) = ∫⁻ τ, ∫⁻ w, F (elapsedPhysicalPoint e.1.time (τ, w))
      ∂K.master (elapsedQuery e.1.time (stripPoleState H T e) τ)
      ∂elapsedVolume (stripHorizon T e.1.time)

/-- The coordinate image of the unique Green measure has the exact Green action. -/
theorem stripGreenOfKernel_spec :
    IsStripGreen H K T e (stripGreenOfKernel H K T e) := by
  intro F hF
  rw [stripGreenOfKernel, lintegral_map hF (measurable_elapsedPhysicalPoint _ _)]
  have hs := greenMeasure_spec K e.1.time (stripHorizon T e.1.time)
    (stripHorizon_pos H T e) (Measure.dirac (stripPoleState H T e))
    (fun q => F (elapsedPhysicalPoint e.1.time q))
    (hF.comp (measurable_elapsedPhysicalPoint _ _))
  refine hs.trans ?_
  have : ProbabilityTheory.IsFiniteKernel
      (elapsedKernel K e.1.time (stripHorizon T e.1.time)) := by
    unfold elapsedKernel
    infer_instance
  have hm : Measurable (fun p : EvolutionState (intervalDomain H) (fun _ => 0) e.1.time =>
      ∫⁻ τ, ∫⁻ w, F (elapsedPhysicalPoint e.1.time (τ, w))
        ∂K.master (elapsedQuery e.1.time p τ)
        ∂elapsedVolume (stripHorizon T e.1.time)) := by
    have hi : Measurable (fun q :
        (EvolutionState (intervalDomain H) (fun _ => 0) e.1.time ×
          ElapsedTime (stripHorizon T e.1.time)) × EvolutionAmbientState 1 =>
        F (elapsedPhysicalPoint e.1.time (q.1.2, q.2))) :=
      hF.comp ((measurable_elapsedPhysicalPoint _ _).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (hi.lintegral_kernel_prod_right'
      (κ := elapsedKernel K e.1.time (stripHorizon T e.1.time))).lintegral_prod_right
  exact lintegral_dirac' _ hm

end

/-- The canonical autonomous measure has the literal killed-kernel integration formula. -/
theorem stripGreen_lintegral (T : WithTop ℝ)
    (e : StripPole H T) (F : Point → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂stripGreen hH hLE hlam hLam A H T e) =
      ∫⁻ τ, ∫⁻ w, F (elapsedPhysicalPoint e.1.time (τ, w))
        ∂(stripEvolution hH hLE hlam hLam A H).2.master
          (elapsedQuery e.1.time (stripPoleState H T e) τ)
        ∂elapsedVolume (stripHorizon T e.1.time) :=
  stripGreenOfKernel_spec H _ T e F hF
end

section
open Set MeasureTheory HypoellipticAleksandrov SectionTwo
open scoped ENNReal
/-- A finite valid pole is also valid for the infinite terminal horizon. -/
def stripPoleInfinite (H : Interval) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    StripPole H ⊤ := ⟨e.1, WithTop.coe_lt_top _, e.2.2⟩

/-- Truncating the actual infinite-horizon Green measure gives the finite-horizon measure. -/
theorem stripGreenOfKernel_horizonRestriction (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) :
    stripGreenOfKernel H K T e =
      (stripGreenOfKernel H K ⊤ (stripPoleInfinite H T e)).restrict {p | p.time < T} := by
  let R := ENNReal.ofReal (T - e.1.time)
  have hR : 0 < T - e.1.time := sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)
  have hh := greenMeasure_horizonRestriction K e.1.time R ⊤ le_top
    (Measure.dirac (stripPoleState H T e))
    (greenMeasure K e.1.time R (stripHorizon_pos H T e) _)
    (greenMeasure K e.1.time ⊤ ENNReal.zero_lt_top _)
    (greenMeasure_spec K _ _ _ _) (greenMeasure_spec K _ _ _ _)
  have hm : Measurable (fun q : ElapsedTime R × EvolutionAmbientState 1 =>
      (elapsedInclusion (show R ≤ ⊤ from le_top) q.1, q.2)) :=
    ((measurable_elapsedInclusion le_top).comp measurable_fst).prodMk measurable_snd
  have hs : {q : ElapsedTime ⊤ × EvolutionAmbientState 1 | ENNReal.ofReal q.1.1 < R} =
      elapsedPhysicalPoint e.1.time ⁻¹' {p : Point | p.time < T} := by
    ext q
    change ENNReal.ofReal q.1.1 < ENNReal.ofReal (T - e.1.time) ↔ e.1.time + q.1.1 < T
    rw [ENNReal.ofReal_lt_ofReal_iff hR]
    constructor <;> intro h <;> linarith
  have hh' := congrArg (fun μ => μ.map (elapsedPhysicalPoint e.1.time)) hh
  rw [Measure.map_map (measurable_elapsedPhysicalPoint _ _) hm, hs,
    ← Measure.restrict_map (measurable_elapsedPhysicalPoint _ _)
      (show MeasurableSet {p : Point | p.time < T} from
        (isOpen_Iio.preimage continuous_time).measurableSet)] at hh'
  exact hh'
end

section
open Set MeasureTheory HypoellipticAleksandrov SectionTwo
open scoped ENNReal ProbabilityTheory
section
variable (H : Interval)

private def infinitePoleQuery (q : StripPole H ⊤ × ElapsedTime ⊤) :
    EvolutionQuery (intervalDomain H) (fun _ => 0) :=
  ⟨(q.1.1.time, (q.1.1.time + q.2.1, (q.1.1.velocity, q.1.1.position))),
    le_add_of_nonneg_right q.2.2.1.le, (stripPoleState H ⊤ q.1).2⟩

private theorem measurable_infinitePoleQuery :
    Measurable (infinitePoleQuery H) := by
  have ht : Measurable (fun q : StripPole H ⊤ × ElapsedTime ⊤ => q.1.1.time) :=
    (continuous_time.measurable.comp measurable_subtype_coe).comp measurable_fst
  have hv : Measurable (fun q : StripPole H ⊤ × ElapsedTime ⊤ => q.1.1.velocity) :=
    (continuous_velocity.measurable.comp measurable_subtype_coe).comp measurable_fst
  have hx : Measurable (fun q : StripPole H ⊤ × ElapsedTime ⊤ => q.1.1.position) :=
    (continuous_position.measurable.comp measurable_subtype_coe).comp measurable_fst
  have hτ : Measurable (fun q : StripPole H ⊤ × ElapsedTime ⊤ => q.2.1) :=
    measurable_subtype_coe.comp measurable_snd
  apply Measurable.subtype_mk
  exact ht.prodMk ((ht.add hτ).prodMk (hv.prodMk hx))

/-- Set evaluations of the infinite-horizon measure are Borel in the actual valid pole. -/
theorem stripGreenOfKernel_infinite_measurable_apply
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (E : Set Point)
    (hE : MeasurableSet E) :
    Measurable (fun e : StripPole H ⊤ => stripGreenOfKernel H K ⊤ e E) := by
  let κ := K.master.comap (infinitePoleQuery H) (measurable_infinitePoleQuery H)
  have : ProbabilityTheory.IsFiniteKernel κ := by dsimp [κ]; infer_instance
  have ht : Measurable (fun q : (StripPole H ⊤ × ElapsedTime ⊤) × EvolutionAmbientState 1 =>
      q.1.1.1.time + q.1.2.1) :=
    ((continuous_time.measurable.comp measurable_subtype_coe).comp measurable_fst.fst).add
      (measurable_subtype_coe.comp measurable_fst.snd)
  have hp : Measurable (fun q : (StripPole H ⊤ × ElapsedTime ⊤) × EvolutionAmbientState 1 =>
      elapsedPhysicalPoint q.1.1.1.time (q.1.2, q.2)) :=
    (KineticPoint.measurable_equivProd_symm 1).comp
      (ht.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have hi0 : Measurable (fun q : StripPole H ⊤ × ElapsedTime ⊤ =>
      ∫⁻ w, E.indicator 1 (elapsedPhysicalPoint q.1.1.time (q.2, w)) ∂κ q) :=
    ((measurable_one.indicator hE).comp hp).lintegral_kernel_prod_right' (κ := κ)
  have hi : Measurable (fun e : StripPole H ⊤ =>
      ∫⁻ τ, ∫⁻ w, E.indicator 1 (elapsedPhysicalPoint e.1.time (τ, w))
        ∂κ (e, τ) ∂elapsedVolume ⊤) := hi0.lintegral_prod_right
  have he : (fun e : StripPole H ⊤ => stripGreenOfKernel H K ⊤ e E) =
      fun e => ∫⁻ τ, ∫⁻ w, E.indicator 1 (elapsedPhysicalPoint e.1.time (τ, w))
        ∂κ (e, τ) ∂elapsedVolume ⊤ := by
    funext e
    rw [← lintegral_indicator_one hE]
    exact stripGreenOfKernel_spec H K ⊤ e _ (measurable_one.indicator hE)
  rw [he]
  exact hi

/-- Every admitted terminal horizon gives Borel pole dependence, without invalid query branches. -/
theorem stripGreenOfKernel_measurable_apply
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : WithTop ℝ)
    (E : Set Point) (hE : MeasurableSet E) :
    Measurable (fun e : StripPole H T => stripGreenOfKernel H K T e E) := by
  cases T with
  | top => exact stripGreenOfKernel_infinite_measurable_apply H K E hE
  | coe t =>
    have hm : Measurable (stripPoleInfinite H t) := measurable_subtype_coe.subtype_mk
    have hEt : MeasurableSet (E ∩ {p : Point | p.time < t}) :=
      hE.inter (isOpen_Iio.preimage continuous_time).measurableSet
    have hi := (stripGreenOfKernel_infinite_measurable_apply H K _ hEt).comp hm
    have he : (fun e : StripPole H (t : WithTop ℝ) => stripGreenOfKernel H K t e E) =
        fun e => stripGreenOfKernel H K ⊤ (stripPoleInfinite H t e)
          (E ∩ {p | p.time < t}) := by
      funext e
      rw [stripGreenOfKernel_horizonRestriction, Measure.restrict_apply hE]
    rw [he]
    exact hi

end

/-- The unique autonomous killed family has the source-required Borel pole dependence. -/
theorem stripGreen_measurable_apply (T : WithTop ℝ)
    (E : Set Point) (hE : MeasurableSet E) :
    Measurable (fun e : StripPole H T => stripGreen hH hLE hlam hLam A H T e E) :=
  stripGreenOfKernel_measurable_apply H _ T E hE
end

section
open Set MeasureTheory HypoellipticAleksandrov Filter HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal
/-- The physical open past strip, without an artificial lower time endpoint. -/
def stripPast (H : Interval) (T : ℝ) : Set Point :=
  {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}

/-- The physical past strip is open in the native topology. -/
theorem isOpen_stripPast (H : Interval) (T : ℝ) : IsOpen (stripPast H T) :=
  (isOpen_Iio.preimage continuous_time).inter
    (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity))

private theorem elapsedPhysicalPoint_mem_stripPast (H : Interval) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) (τ : ElapsedTime (stripHorizon T e.1.time))
    (w : EvolutionAmbientState 1)
    (hw : w ∈ evolutionStateSet (intervalDomain H) (fun _ => 0) (e.1.time + τ.1)) :
    elapsedPhysicalPoint e.1.time (τ, w) ∈ stripPast H T := by
  refine ⟨?_, ?_⟩
  · have hR : 0 < T - e.1.time := sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)
    have hτ : τ.1 < T - e.1.time := (ENNReal.ofReal_lt_ofReal_iff hR).mp τ.2.2
    change e.1.time + τ.1 < T
    linarith
  · have hv : w.1 ∈ intervalDomain H := by
      simpa only [movingDomain, mem_translateSet_iff_sub_mem, sub_zero] using hw.1
    simpa only [stripPast, elapsedPhysicalPoint, Interval.carrier, vecOneCoordinate] using
      mem_oneDimensionalAxisBox_iff.mp hv

/-- Killing and elapsed-time truncation support the actual measure on the open past strip. -/
theorem stripGreenOfKernel_compl_stripPast (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) :
    stripGreenOfKernel H K T e (stripPast H T)ᶜ = 0 := by
  have hD := (isOpen_stripPast H T).measurableSet
  rw [← lintegral_indicator_one hD.compl]
  rw [stripGreenOfKernel_spec H K T e _ (measurable_one.indicator hD.compl)]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Eventually.of_forall
  intro τ
  dsimp only
  rw [← K.terminal_support (elapsedQuery e.1.time (stripPoleState H T e) τ)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem
    (measurableSet_evolutionStateSet (intervalDomain_measurable H) (e.1.time + τ.1))]
    with w hw
  have hn : elapsedPhysicalPoint e.1.time (τ, w) ∉ (stripPast H T)ᶜ := by
    exact not_not.mpr (elapsedPhysicalPoint_mem_stripPast H T e τ w hw)
  exact indicator_of_notMem hn _

/-- Green almost every physical point lies in the open past strip. -/
theorem stripGreenOfKernel_ae_mem_stripPast (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) :
    ∀ᵐ p ∂stripGreenOfKernel H K T e, p ∈ stripPast H T := by
  rw [ae_iff]
  exact stripGreenOfKernel_compl_stripPast H K T e
end

section
open Set MeasureTheory
/-- The physical finite strip, open at both time endpoints. -/
def reconstructionStrip (H : Interval) (sMinus T : ℝ) : Set Point :=
  {p | sMinus < p.time ∧ p.time < T ∧ p.velocity 0 ∈ H.carrier}

/-- The prescribed exit omits the initial velocity face. -/
def reconstructionExit (H : Interval) (sMinus T : ℝ) : Set Point :=
  {p | p.time = T ∧ p.velocity 0 ∈ Icc H.lo H.hi} ∪
    {p | sMinus < p.time ∧ p.time < T ∧
      (p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi)}
end

section
open Set MeasureTheory HypoellipticAleksandrov Parabolic
/-- The reconstruction regularity domain is open. -/
theorem isOpen_reconstructionStrip (H : Interval) (sMinus T : ℝ) :
    IsOpen (reconstructionStrip H sMinus T) :=
  (isOpen_Ioi.preimage continuous_time).inter (isOpen_stripPast H T)

section
variable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)

/-- A C112 test has a continuous scalar kinetic operator on its regularity set. -/
theorem continuousOn_forwardScalarOperator
    {D : Set Point} {phi : Point → ℝ} (hphi : IsKineticC112On phi D) :
    ContinuousOn (forwardScalarOperator A.a phi) D := by
  have hx : Continuous (fun p : Point => p.position 0) :=
    (continuous_apply 0).comp continuous_position
  have hv : Continuous (fun p : Point => p.velocity 0) :=
    (continuous_apply 0).comp continuous_velocity
  have ha : Continuous (fun p : Point => A.a (p.position 0) (p.velocity 0)) :=
    A.smooth.continuous.comp (hx.prodMk hv)
  have hg := (continuous_apply 0).comp_continuousOn
    hphi.continuousOn_kineticPositionGradient
  have hh := (continuous_apply 0).comp_continuousOn
    ((continuous_apply 0).comp_continuousOn hphi.continuousOn_kineticVelocityHessian)
  exact (hphi.continuousOn_kineticTimeDerivative.add (hv.continuousOn.mul hg)).add
    (ha.continuousOn.mul hh)

/-- The source assumptions supply an actual zero-extended bounded Borel negative operator. -/
theorem exists_bounded_reconstruction_source
    (H : Interval) (sMinus T : ℝ) (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hb : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    ∃ g : BoundedBorel Point,
      (∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) ∧
      (∀ p ∉ reconstructionStrip H sMinus T, g p = 0) := by
  classical
  obtain ⟨M, hM⟩ := hb
  let D := reconstructionStrip H sMinus T
  let f : Point → ℝ := D.piecewise (fun p => -forwardScalarOperator A.a phi p) (fun _ => 0)
  have hm : Measurable f :=
    (continuousOn_forwardScalarOperator A hphi).neg.measurable_piecewise
      continuous_const.continuousOn (isOpen_reconstructionStrip H sMinus T).measurableSet
  have hb' : ∀ p, |f p| ≤ max M 0 := by
    intro p
    by_cases hp : p ∈ D
    · dsimp only [f]
      rw [piecewise_eq_of_mem D _ _ hp, abs_neg]
      exact (hM p hp).2.trans (le_max_left _ _)
    · dsimp only [f]
      rw [piecewise_eq_of_notMem D _ _ hp, abs_zero]
      exact le_max_right _ _
  let g : BoundedBorel Point := ⟨f, hm, ⟨max M 0, le_max_right _ _, hb'⟩⟩
  refine ⟨g, ?_, ?_⟩
  · intro p hp
    change f p = _
    exact piecewise_eq_of_mem D _ _ hp
  · intro p hp
    change f p = _
    exact piecewise_eq_of_notMem D _ _ hp
end

end

section
open HypoellipticAleksandrov Parabolic Evolution
/-- Convert a packed native point to the physical `(time, position, velocity)` point. -/
def reconstructionPhysicalPoint (x : EvolutionVec 1) : Point :=
  ⟨timeCoord 1 x, transportedCoord 1 x, diffusedCoord 1 x⟩

/-- The physical unpacking map is continuous. -/
theorem continuous_reconstructionPhysicalPoint : Continuous reconstructionPhysicalPoint :=
  TheoremA.continuous_sectionTwoPoint 1 |>.comp (evolutionHomeomorph 1).continuous

section
variable (x : EvolutionVec 1)

private theorem physical_time_line (t : ℝ) :
    reconstructionPhysicalPoint (x + t • basisT) =
      ⟨timeCoord 1 x + t, transportedCoord 1 x, diffusedCoord 1 x⟩ := by
  simp [reconstructionPhysicalPoint, basisT]

private theorem physical_velocity_line (i : Fin 1) (t : ℝ) :
    reconstructionPhysicalPoint (x + t • basisV i) =
      ⟨timeCoord 1 x, transportedCoord 1 x,
        diffusedCoord 1 x + t • basisVec i⟩ := by
  simp [reconstructionPhysicalPoint, basisV, basisVec]

private theorem physical_position_line (i : Fin 1) (t : ℝ) :
    reconstructionPhysicalPoint (x + t • basisZ i) =
      ⟨timeCoord 1 x, transportedCoord 1 x + t • basisVec i,
        diffusedCoord 1 x⟩ := by
  simp [reconstructionPhysicalPoint, basisZ, basisVec]

end

section
variable {phi : Point → ℝ} {D : Set Point} (hphi : IsKineticC112On phi D) {x : EvolutionVec 1} (hx : reconstructionPhysicalPoint x ∈ D)
include hphi hx

/-- The physical time slice supplies the packed time line derivative. -/
theorem reconstruction_time_hasLineDerivAt :
    HasLineDerivAt ℝ (phi ∘ reconstructionPhysicalPoint)
      (kineticTimeDerivative phi (reconstructionPhysicalPoint x)) x basisT := by
  have h := (hphi.timeSlice_hasDerivAt hx).comp_of_eq
    (h := fun t : ℝ => timeCoord 1 x + t) (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_add (timeCoord 1 x))
    (by simp [reconstructionPhysicalPoint])
  unfold HasLineDerivAt
  simp only [Function.comp_def, physical_time_line]
  simpa only [Function.comp_def, mul_one, reconstructionPhysicalPoint] using! h

/-- The physical velocity slice supplies each packed diffused line derivative. -/
theorem reconstruction_velocity_hasLineDerivAt (i : Fin 1) :
    HasLineDerivAt ℝ (phi ∘ reconstructionPhysicalPoint)
      (kineticVelocityGradient phi (reconstructionPhysicalPoint x) i) x (basisV i) := by
  have h := ((hphi.velocitySlice_contDiffAt hx).differentiableAt (by norm_num)).hasFDerivAt
    |>.hasLineDerivAt (basisVec i)
  unfold HasLineDerivAt
  simp only [Function.comp_def, physical_velocity_line]
  exact h

/-- The physical position slice supplies each packed transported line derivative. -/
theorem reconstruction_position_hasLineDerivAt (i : Fin 1) :
    HasLineDerivAt ℝ (phi ∘ reconstructionPhysicalPoint)
      (kineticPositionGradient phi (reconstructionPhysicalPoint x) i) x (basisZ i) := by
  have h := ((hphi.positionSlice_contDiffAt hx).differentiableAt (by norm_num)).hasFDerivAt
    |>.hasLineDerivAt (basisVec i)
  unfold HasLineDerivAt
  simp only [Function.comp_def, physical_position_line]
  exact h

/-- Differentiating a physical velocity gradient entry gives the actual Hessian entry. -/
theorem reconstruction_hessian_hasLineDerivAt (i j : Fin 1) :
    HasLineDerivAt ℝ
      (fun y => kineticVelocityGradient phi (reconstructionPhysicalPoint y) i)
      (kineticVelocityHessian phi (reconstructionPhysicalPoint x) j i) x (basisV j) := by
  let p := reconstructionPhysicalPoint x
  let f : Vec 1 → ℝ := fun v => phi ⟨p.time, p.position, v⟩
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p.velocity :=
    ((hphi.velocitySlice_contDiffAt hx).fderiv_right (m := 1) (by norm_num))
      |>.differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ (classicalGradient f) p.velocity := by
    apply differentiableAt_pi.mpr
    intro k
    exact hd.clm_apply (differentiableAt_const (basisVec k))
  have h := (hasFDerivAt_pi'.mp hg.hasFDerivAt i).hasLineDerivAt (basisVec j)
  unfold HasLineDerivAt
  simp only [physical_velocity_line]
  exact h
end

end

section
open Set MeasureTheory HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal
/-- Finite time bounds the actual killed Green measure, without a normalization factor. -/
theorem stripGreenOfKernel_finite_time_mass (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    stripGreenOfKernel H K T e univ ≤ ENNReal.ofReal (T - e.1.time) := by
  have hR := sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)
  rw [stripGreenOfKernel, Measure.map_apply (measurable_elapsedPhysicalPoint _ _)
    MeasurableSet.univ, preimage_univ]
  have h := greenMeasure_mass_le K e.1.time (T - e.1.time) hR
    (Measure.dirac (stripPoleState H T e)) _
    (greenMeasure_spec K e.1.time _ (stripHorizon_pos H T e) _)
  simpa using! h

/-- The finite-time mass bound for the unique autonomous killed family. -/
theorem stripGreen_finite_time_mass (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) :
    stripGreen hH hLE hlam hLam A H T e univ ≤ ENNReal.ofReal (T - e.1.time) :=
  stripGreenOfKernel_finite_time_mass H _ T e
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
