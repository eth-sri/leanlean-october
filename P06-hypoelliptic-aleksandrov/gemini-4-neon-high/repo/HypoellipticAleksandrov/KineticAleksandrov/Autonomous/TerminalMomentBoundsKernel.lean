module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionNested
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SurvivalOccupation
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripIntervalBoundary
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SurvivalIteration
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TailRestartTime
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMass
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AutonomyGenerator
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsScaling
import Mathlib.Tactic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE Real
open SectionTwo ProbabilityTheory HypoellipticAleksandrov.Parabolic Filter HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal Topology
open HypoellipticAleksandrov MeasureTheory Set

variable {lam Lam : ℝ}

/-- The genuine nested-strip identities for a finite measure supported in the smaller open strip.
The source's strict lower-time support, omitted by the planned signature, is restored here. -/
theorem strip_nested
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ) (_hT : sMinus < T)
    (nu : Measure (FiniteUnionPole H1 (T : WithTop ℝ))) [IsFiniteMeasure nu]
    (hnu : ∀ᵐ e ∂nu, sMinus < e.1.time) :
    let nu2 := nu.map (finiteUnionNestedPoleInclusion H1 H2 hsub T)
    let tau := finiteUnionRestartPoleMeasure hH hLE hlam hLam A H1 H2 sMinus T nu
    finiteUnionGreenMixture hH hLE hlam hLam A H2 T nu2 =
      finiteUnionGreenMixture hH hLE hlam hLam A H1 T nu +
        finiteUnionGreenMixture hH hLE hlam hLam A H2 T tau ∧
    finiteUnionExitMixture hH hLE hlam hLam A H2 T nu2 =
      (finiteUnionExitMixture hH hLE hlam hLam A H1 T nu).restrict
        (finiteUnionExitSet H2 sMinus T) +
        finiteUnionExitMixture hH hLE hlam hLam A H2 T tau := by
  let inc := finiteUnionNestedPoleInclusion H1 H2 hsub (T : WithTop ℝ)
  let k := finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 sMinus T
  have hinc := measurable_finiteUnionNestedPoleInclusion H1 H2 hsub T
  have hk := finiteUnionPointRestartPoles_measurable
    hH hLE hlam hLam A H1 H2 sMinus T
  have hG1 := finiteUnionGreen_measurable hH hLE hlam hLam A H1 (T : WithTop ℝ)
  have hG2 := finiteUnionGreen_measurable hH hLE hlam hLam A H2 (T : WithTop ℝ)
  have hO1 := finiteUnionExit_measurable hH hLE hlam hLam A H1 T
  have hO2 := finiteUnionExit_measurable hH hLE hlam hLam A H2 T
  have hτ := finiteUnionRestartPoleMeasure_disintegration
    hH hLE hlam hLam A H1 H2 sMinus T nu
  have hpoint : ∀ᵐ e ∂nu,
      finiteUnionGreen hH hLE hlam hLam A H2 T (inc e) =
        finiteUnionGreen hH hLE hlam hLam A H1 T e +
          (k e).bind (finiteUnionGreen hH hLE hlam hLam A H2 T) ∧
      finiteUnionExit hH hLE hlam hLam A H2 T (inc e) =
        (finiteUnionExit hH hLE hlam hLam A H1 T e).restrict
          (finiteUnionExitSet H2 sMinus T) +
            (k e).bind (finiteUnionExit hH hLE hlam hLam A H2 T) := by
    filter_upwards [hnu] with e he
    exact strip_nested_union_point hH hLE hlam hLam A H1 H2 hsub sMinus T e he
  constructor
  · have hmap := nested_bind_map nu inc hinc _ hG2
    have hp := Measure.bind_congr_right (hpoint.mono (fun _ hp => hp.1))
    have hadd := nested_bind_add nu _ _ hG1 ((Measure.measurable_bind' hG2).comp hk)
    have hassoc := Measure.bind_bind hk.aemeasurable hG2.aemeasurable
      (m := nu)
    have hlast := congrArg (fun τ => τ.bind (finiteUnionGreen hH hLE hlam hLam A H2 T)) hτ
    exact hmap.trans (hp.trans (hadd.trans
      (congrArg₂ (· + ·) rfl (hassoc.symm.trans hlast.symm))))
  · have hmap := nested_bind_map nu inc hinc _ hO2
    have hp := Measure.bind_congr_right (hpoint.mono (fun _ hp => hp.2))
    have hrestrict := nested_bind_restrict nu _ hO1 (finiteUnionExitSet H2 sMinus T)
      (measurableSet_finiteUnionExitSet H2 sMinus T)
    have hadd := nested_bind_add nu _ _
      (nested_measurable_family_restrict _ hO1 _ (measurableSet_finiteUnionExitSet H2 sMinus T))
      ((Measure.measurable_bind' hO2).comp hk)
    have hassoc := Measure.bind_bind hk.aemeasurable hO2.aemeasurable (m := nu)
    have hlast := congrArg (fun τ => τ.bind (finiteUnionExit hH hLE hlam hLam A H2 T)) hτ
    exact hmap.trans (hp.trans (hadd.trans
      (congrArg₂ (· + ·) hrestrict.symm (hassoc.symm.trans hlast.symm))))

/-- Twice the uniform quadratic occupation time of the clock's active interval. -/
def activeHalfMassTime (lam : ℝ) (c : Clock) : ℝ := 9 * c.r ^ 2 / (16 * lam)

section
variable {lam : ℝ} (hlam : 0 < lam) (c : Clock)
include hlam

/-- Positive ellipticity and radius give a strictly positive half-mass time. -/
theorem activeHalfMassTime_pos :
    0 < activeHalfMassTime lam c := by
  unfold activeHalfMassTime
  have hr := c.positive
  positivity

/-- Every active pole has the same uniform upper bound on quadratic occupation. -/
theorem active_quadratic_occupation_le
    (v : ℝ) :
    (v - c.activeInterval.lo) * (c.activeInterval.hi - v) / (2 * lam) ≤
      activeHalfMassTime lam c / 2 := by
  apply (div_le_iff₀ (by positivity : 0 < 2 * lam)).mpr
  have he : activeHalfMassTime lam c / 2 * (2 * lam) = 9 * c.r ^ 2 / 16 := by
    unfold activeHalfMassTime
    field_simp
  rw [he]
  change (v - (c.vbar - 3 * c.r / 4)) * (c.vbar + 3 * c.r / 4 - v) ≤ _
  nlinarith only [sq_nonneg (v - c.vbar)]

end

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)

/-- The actual killed kernel has lost at least half its mass at this common elapsed time. -/
theorem active_survival_half_mass
    (A : SmoothAutonomous lam Lam) (c : Clock) (s : ℝ)
    (z : EvolutionState (intervalDomain c.activeInterval) (fun _ => 0) s) :
    let D := activeHalfMassTime lam c
    stripSurvivingMass c.activeInterval (stripEvolution hH hLE hlam hLam A c.activeInterval)
      s (s + D) (le_add_of_nonneg_right (activeHalfMassTime_pos hlam c).le) z ≤ 1 / 2 := by
  let D := activeHalfMassTime lam c
  have hD := activeHalfMassTime_pos hlam c
  let E := stripEvolution hH hLE hlam hLam A c.activeInterval
  have hE := stripEvolution_spec hH hLE hlam hLam A c.activeInterval
  let p : Point := ⟨s, z.1.2, z.1.1⟩
  have hv : p.velocity 0 ∈ c.activeInterval.carrier := by
    have hh := z.2.1
    apply mem_translateSet_iff_sub_mem.mp at hh
    simpa only [p, sub_zero, intervalDomain, mem_oneDimensionalAxisBox_iff,
      vecOneCoordinate, Interval.carrier] using hh
  let e : StripPole c.activeInterval ((s + D : ℝ) : WithTop ℝ) :=
    ⟨p, WithTop.coe_lt_coe.mpr (lt_add_of_pos_right s hD), hv⟩
  have hz : stripPoleState c.activeInterval (s + D) e = z := Subtype.ext rfl
  have hlo := stripSurvivingMass_mul_time_le_green A c.activeInterval E hE (s + D) e
  have hhi := stripGreen_finite_quadratic_mass hH hLE hlam hLam A c.activeInterval
    (s + D) e
  have hb := hlo.trans (hhi.trans
    (ENNReal.ofReal_le_ofReal (active_quadratic_occupation_le hlam c (p.velocity 0))))
  change ENNReal.ofReal ((s + D) - s) *
      ENNReal.ofReal (stripSurvivingMass c.activeInterval E s (s + D) _
        (stripPoleState c.activeInterval (s + D) e)) ≤ ENNReal.ofReal (D / 2) at hb
  rw [hz, add_sub_cancel_left] at hb
  have hm := (stripSurvivingMass_bounds A c.activeInterval E hE s (s + D)
    (le_add_of_nonneg_right hD.le) z).1
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le,
    ENNReal.toReal_ofReal hm, ENNReal.toReal_ofReal (by positivity)] at hr
  dsimp only
  nlinarith only [hr, hD]

/-- The literal remaining killed mass from an interior active pole at nonnegative elapsed time. -/
def activeSurvivingMass
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
    (he : e.velocity 0 ∈ c.active) (t : ℝ) (ht : 0 ≤ t) : ℝ :=
  stripSurvivingMass c.activeInterval (stripEvolution hH hLE hlam hLam A c.activeInterval)
    e.time (e.time + t) (le_add_of_nonneg_right ht)
    (stripPoleState c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩)

/-- Uniform exponential decay of surviving killed mass, with constants depending only on
ellipticity and with every pole in the whole active interval allowed. -/
theorem active_survival_exp :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (e : Point) (he : e.velocity 0 ∈ c.active) (t : ℝ) (ht : 0 ≤ t),
      activeSurvivingMass hH hLE hlam hLam A c e he t ht ≤
        C * exp (-c₀ * t / c.r ^ 2) := by
  have hlog : 0 < log (2 : ℝ) := log_pos (by norm_num)
  refine ⟨2, 16 * lam * log 2 / 9, by norm_num, by positivity, ?_⟩
  intro A c e he t ht
  let E := stripEvolution hH hLE hlam hLam A c.activeInterval
  have hE := stripEvolution_spec hH hLE hlam hLam A c.activeInterval
  have hb := stripSurvivingMass_exp_of_half_mass A c.activeInterval E hE
    (activeHalfMassTime lam c) (activeHalfMassTime_pos hlam c)
    (active_survival_half_mass hH hLE hlam hLam A c) e.time t ht
    (stripPoleState c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩)
  have heq : -log 2 * t / activeHalfMassTime lam c =
      -(16 * lam * log 2 / 9) * t / c.r ^ 2 := by
    unfold activeHalfMassTime
    field_simp [hlam.ne', c.positive.ne']
  rw [heq] at hb
  exact hb

end

section
variable (H : Interval) (s : ℝ)

/-- Put a native terminal state on its physical absolute-time slice. -/
def activeRestartPoint
    (w : EvolutionState (intervalDomain H) (fun _ => 0) s) : Point :=
  ⟨s, w.1.2, w.1.1⟩

/-- Restoring physical coordinates on a fixed time slice is measurable. -/
theorem measurable_activeRestartPoint :
    Measurable (activeRestartPoint H s) := by
  exact (KineticPoint.measurable_equivProd_symm 1).comp
    (measurable_const.prodMk
      ((measurable_snd.comp measurable_subtype_coe).prodMk
        (measurable_fst.comp measurable_subtype_coe)))

end

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) (t : ℝ) (ht : 0 ≤ t)

/-- The surviving terminal measure, restored to the source's physical spacetime coordinates. -/
def activeRestartMeasure : Measure Point :=
  ((stripEvolution hH hLE hlam hLam A c.activeInterval).2.fiberKernel
    (intervalDomain_measurable c.activeInterval) e.time (e.time + t)
    (le_add_of_nonneg_right ht)
    (stripPoleState c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩)).map
      (activeRestartPoint c.activeInterval (e.time + t))

/-- The mass of the remaining terminal measure is exactly the surviving killed mass. -/
theorem activeRestartMeasure_mass :
    activeRestartMeasure hH hLE hlam hLam A c e he t ht univ =
      ENNReal.ofReal (activeSurvivingMass hH hLE hlam hLam A c e he t ht) := by
  let E := stripEvolution hH hLE hlam hLam A c.activeInterval
  let z := stripPoleState c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩
  have hmass := stripSurvivingMass_eq_kernel_mass A c.activeInterval E
    (stripEvolution_spec hH hLE hlam hLam A c.activeInterval)
    e.time (e.time + t) (le_add_of_nonneg_right ht) z
  change (Measure.map (activeRestartPoint c.activeInterval (e.time + t))
    (E.2.fiberKernel (intervalDomain_measurable c.activeInterval)
      e.time (e.time + t) (le_add_of_nonneg_right ht) z)) univ =
    ENNReal.ofReal (stripSurvivingMass c.activeInterval E
      e.time (e.time + t) (le_add_of_nonneg_right ht) z)
  rw [Measure.map_apply (measurable_activeRestartPoint _ _) MeasurableSet.univ,
    preimage_univ, hmass]
  exact (ENNReal.ofReal_toReal
    ((E.2.fiberKernel_mass_le_one (intervalDomain_measurable c.activeInterval)
      e.time (e.time + t) (le_add_of_nonneg_right ht) z).trans_lt
        ENNReal.one_lt_top).ne).symm

end

/-- Remaining terminal mass obeys the source uniform exponential decay. -/
theorem activeRestartMeasure_mass_exp
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (e : Point) (he : e.velocity 0 ∈ c.active) (t : ℝ) (ht : 0 ≤ t),
      activeRestartMeasure hH hLE hlam hLam A c e he t ht univ ≤
        ENNReal.ofReal (C * exp (-c₀ * t / c.r ^ 2)) := by
  obtain ⟨C, c₀, hC, hc₀, hb⟩ := active_survival_exp hH hLE hlam hLam
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro A c e he t ht
  rw [activeRestartMeasure_mass]
  exact ENNReal.ofReal_le_ofReal (hb A c e he t ht)

/-- Killed-kernel composition restarts every measurable nonnegative physical terminal test. -/
theorem tailRestart_master_lintegral
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (s r u : ℝ) (hsr : s ≤ r) (hru : r ≤ u)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s)
    (F : Point → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F ⟨u, w.2, w.1⟩ ∂E.2.master ⟨(s, u, z.1), hsr.trans hru, z.2⟩) =
      ∫⁻ a, ∫⁻ w, F ⟨u, w.2, w.1⟩
        ∂E.2.master ⟨(r, u, a.1), hru, a.2⟩
        ∂E.2.fiberKernel (intervalDomain_measurable H) s r hsr z := by
  have hG : Measurable (fun w : EvolutionAmbientState 1 => F ⟨u, w.2, w.1⟩) :=
    hF.comp ((KineticPoint.measurable_equivProd_symm 1).comp
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
  have hmap := E.2.map_fiberKernel_eq_master (intervalDomain_measurable H)
    s u (hsr.trans hru) z
  change (∫⁻ w, F ⟨u, w.2, w.1⟩ ∂E.2.master
    (evolutionQueryOfState (intervalDomain H) (fun _ => 0) s u (hsr.trans hru) z)) = _
  rw [← hmap, lintegral_map hG measurable_subtype_coe,
    hE.2.2.2 s r u hsr hru]
  refine (Kernel.lintegral_comp _ _ z
    (g := fun a : EvolutionState (intervalDomain H) (fun _ => 0) u =>
      F ⟨u, a.1.2, a.1.1⟩)
    (hG.comp measurable_subtype_coe)).trans ?_
  apply lintegral_congr
  intro a
  have hm := E.2.map_fiberKernel_eq_master (intervalDomain_measurable H) r u hru a
  change _ = (∫⁻ w, F ⟨u, w.2, w.1⟩ ∂E.2.master
    (evolutionQueryOfState (intervalDomain H) (fun _ => 0) r u hru a))
  rw [← hm, lintegral_map hG measurable_subtype_coe]

section
variable (H : Interval) (r : ℝ)

/-- Restore a native state as a valid infinite-horizon pole. -/
def tailRestartPole
    (a : EvolutionState (intervalDomain H) (fun _ => 0) r) : StripPole H ⊤ :=
  ⟨activeRestartPoint H r a, WithTop.coe_lt_top _, by
    have ha := mem_translateSet_iff_sub_mem.mp a.2.1
    simpa only [activeRestartPoint, sub_zero, intervalDomain,
      mem_oneDimensionalAxisBox_iff, vecOneCoordinate, Interval.carrier] using ha⟩

/-- The physical restarted pole is Borel in its native state. -/
theorem measurable_tailRestartPole :
    Measurable (tailRestartPole H r) :=
  (measurable_activeRestartPoint H r).subtype_mk

/-- Native terminal states recover their unchanged coordinates as physical poles. -/
theorem tailRestartPole_state
    (a : EvolutionState (intervalDomain H) (fun _ => 0) r) :
    stripPoleState H ⊤ (tailRestartPole H r a) = a := by
  apply Subtype.ext
  rfl

/-- The restarted master query is jointly measurable in elapsed time and state. -/
def tailRestartQuery
    (q : ElapsedTime ⊤ × EvolutionState (intervalDomain H) (fun _ => 0) r) :
    EvolutionQuery (intervalDomain H) (fun _ => 0) :=
  ⟨(r, r + q.1.1, q.2.1), le_add_of_nonneg_right q.1.2.1.le, q.2.2⟩

/-- The jointly varying restart query uses the already fixed Borel master kernel. -/
theorem measurable_tailRestartQuery :
    Measurable (tailRestartQuery H r) := by
  apply Measurable.subtype_mk
  exact measurable_const.prodMk
    ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk
      (measurable_subtype_coe.comp measurable_snd))

end

section
variable (H : Interval) (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))

/-- Fubini for the actual restarted master action requires no selected density family. -/
theorem tailRestart_action_swap (r : ℝ)
    (nu : Measure (EvolutionState (intervalDomain H) (fun _ => 0) r))
    [IsFiniteMeasure nu] (F : Point → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ tau, ∫⁻ a, ∫⁻ w, F ⟨r + tau.1, w.2, w.1⟩
      ∂K.master (tailRestartQuery H r (tau, a)) ∂nu ∂elapsedVolume ⊤) =
      ∫⁻ a, ∫⁻ p, F p ∂stripGreenOfKernel H K ⊤ (tailRestartPole H r a) ∂nu := by
  let k := K.master.comap (tailRestartQuery H r) (measurable_tailRestartQuery H r)
  have : IsFiniteKernel k := by dsimp [k]; infer_instance
  have hm : Measurable (fun q :
      (ElapsedTime ⊤ × EvolutionState (intervalDomain H) (fun _ => 0) r) ×
        EvolutionAmbientState 1 => F ⟨r + q.1.1.1, q.2.2, q.2.1⟩) :=
    hF.comp ((KineticPoint.measurable_equivProd_symm 1).comp
      ((measurable_const.add
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
        (measurable_snd.snd.prodMk measurable_snd.fst)))
  have hi := hm.lintegral_kernel_prod_right' (κ := k)
  rw [lintegral_lintegral_swap hi.aemeasurable]
  apply lintegral_congr
  intro a
  rw [stripGreenOfKernel_spec H K ⊤ (tailRestartPole H r a) F hF,
    tailRestartPole_state]
  rfl

/-- The physical Green integrand is Borel in positive elapsed time. -/
theorem tailGreen_integrand_measurable (s : ℝ)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s)
    (F : Point → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun tau : ElapsedTime ⊤ => ∫⁻ w,
      F (elapsedPhysicalPoint s (tau, w)) ∂K.master (elapsedQuery s z tau)) := by
  let k := elapsedKernel K s ⊤
  have : IsFiniteKernel k := by dsimp [k, elapsedKernel]; infer_instance
  have hm : Measurable (fun q :
      (EvolutionState (intervalDomain H) (fun _ => 0) s × ElapsedTime ⊤) ×
        EvolutionAmbientState 1 => F (elapsedPhysicalPoint s (q.1.2, q.2))) :=
    hF.comp ((measurable_elapsedPhysicalPoint s ⊤).comp
      (measurable_fst.snd.prodMk measurable_snd))
  exact (hm.lintegral_kernel_prod_right' (κ := k)).comp
    (measurable_const.prodMk measurable_id)

end

/-- Every strict Green tail equals the actual native terminal mixture of restarted Greens. -/
theorem tailRestart_green_identity
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (e : StripPole H ⊤) (t : ℝ) (ht : 0 ≤ t) :
    (stripGreenOfKernel H E.2 ⊤ e).restrict {p | e.1.time + t < p.time} =
      (E.2.fiberKernel (intervalDomain_measurable H) e.1.time (e.1.time + t)
        (le_add_of_nonneg_right ht) (stripPoleState H ⊤ e)).bind
          (fun a => stripGreenOfKernel H E.2 ⊤ (tailRestartPole H (e.1.time + t) a)) := by
  let r := e.1.time + t
  let z := stripPoleState H ⊤ e
  let nu := E.2.fiberKernel (intervalDomain_measurable H) e.1.time r
    (le_add_of_nonneg_right ht) z
  have : IsFiniteMeasure nu :=
    ⟨(E.2.fiberKernel_mass_le_one (intervalDomain_measurable H)
      e.1.time r (le_add_of_nonneg_right ht) z).trans_lt ENNReal.one_lt_top⟩
  have hk :=
    (Measure.measurable_measure.mpr (fun B hB =>
      stripGreenOfKernel_infinite_measurable_apply H E.2 B hB)).comp
        (measurable_tailRestartPole H r)
  apply Measure.ext_of_lintegral
  intro F hF
  have hL : MeasurableSet {p : Point | e.1.time + t < p.time} :=
    continuous_time.measurable measurableSet_Ioi
  rw [← lintegral_indicator hL,
    stripGreenOfKernel_spec H E.2 ⊤ e _ (hF.indicator hL)]
  have hi := tailGreen_integrand_measurable H E.2 e.1.time z F hF
  have heq : (fun tau : ElapsedTime ⊤ => ∫⁻ w,
      {p : Point | e.1.time + t < p.time}.indicator F
        (elapsedPhysicalPoint e.1.time (tau, w))
        ∂E.2.master (elapsedQuery e.1.time z tau)) =
      {tau : ElapsedTime ⊤ | t < tau.1}.indicator
        (fun tau => ∫⁻ w, F (elapsedPhysicalPoint e.1.time (tau, w))
          ∂E.2.master (elapsedQuery e.1.time z tau)) := by
    funext tau
    by_cases hh : t < tau.1
    · have hh' : e.1.time + t < e.1.time + tau.1 := by linarith
      simp only [indicator, mem_ofPred_eq, elapsedPhysicalPoint, hh, hh', ite_true]
    · have hh' : ¬e.1.time + t < e.1.time + tau.1 := by simpa using hh
      simp only [indicator, mem_ofPred_eq, elapsedPhysicalPoint,
        hh, hh', ite_false, lintegral_zero]
  change (∫⁻ tau, (fun tau : ElapsedTime ⊤ => ∫⁻ w,
    {p : Point | e.1.time + t < p.time}.indicator F
      (elapsedPhysicalPoint e.1.time (tau, w))
      ∂E.2.master (elapsedQuery e.1.time z tau)) tau ∂elapsedVolume ⊤) = _
  rw [heq, lintegral_indicator (show MeasurableSet {tau : ElapsedTime ⊤ | t < tau.1}
      from measurable_subtype_coe measurableSet_Ioi),
    ← tailElapsedShift_map t ht, lintegral_map hi (measurable_tailElapsedShift t ht)]
  have hc : (∫⁻ tau : ElapsedTime ⊤, ∫⁻ w,
      F (elapsedPhysicalPoint e.1.time (tailElapsedShift t ht tau, w))
      ∂E.2.master (elapsedQuery e.1.time z (tailElapsedShift t ht tau))
      ∂elapsedVolume ⊤) =
      ∫⁻ tau : ElapsedTime ⊤, ∫⁻ a, ∫⁻ w, F ⟨r + tau.1, w.2, w.1⟩
        ∂E.2.master (tailRestartQuery H r (tau, a)) ∂nu ∂elapsedVolume ⊤ := by
    apply lintegral_congr
    intro tau
    have hh := tailRestart_master_lintegral A H E hE e.1.time r (r + tau.1)
      (le_add_of_nonneg_right ht) (le_add_of_nonneg_right tau.2.1.le) z F hF
    have htau : e.1.time + (t + tau.1) = r + tau.1 := by dsimp [r]; ring
    simpa only [elapsedPhysicalPoint, tailElapsedShift, elapsedQuery, htau,
      tailRestartQuery, nu] using hh
  rw [hc, tailRestart_action_swap H E.2 r nu F hF]
  exact (Measure.lintegral_bind hk.aemeasurable hF.aemeasurable).symm

/-- Physical scalar phase space, position followed by velocity. -/
abbrev Z := ℝ × ℝ

/-- Scalar projection from the evolution state. -/
def nativeToXV (q : EvolutionAmbientState 1) : Z := (q.2 0, q.1 0)

/-- Whole-space query starting at zero in physical scalar coordinates. -/
def wholeQuery (t : NNReal) (z : Z) : EvolutionQuery autonomousWholeDomain (fun _ => 0) :=
  wholeSpaceQuery 0 t t.property (fun _ => z.2) (fun _ => z.1)

/-- Physical kernel obtained by pushing the actual master measure forward. -/
def kernelXV (E : FullSpaceEvolution) (t : NNReal) (z : Z) : Measure Z :=
  (E.2.master (wholeQuery t z)).map nativeToXV

/-- Coordinate projection is measurable. -/
theorem nativeToXV_measurable : Measurable nativeToXV :=
  (measurable_pi_apply 0 |>.comp measurable_snd).prodMk
    (measurable_pi_apply 0 |>.comp measurable_fst)

/-- Scalar kernels have probability mass. -/
theorem kernelXV_mass_one (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (t : NNReal) (z : Z) : kernelXV E t z univ = 1 := by
  rw [kernelXV, Measure.map_apply nativeToXV_measurable MeasurableSet.univ,
    preimage_univ, fullspace_mass_one hlam A E hE]

/-- Exchange spatial fields, keeping terminal time. -/
def terminalPhysicalPoint (p : Point) : Point := ⟨p.time, p.velocity, p.position⟩

/-- Physical and evolution operators agree under the explicit spatial exchange. -/
theorem terminalPhysicalPoint_operator (a : ℝ → ℝ → ℝ) (W : Point → ℝ) (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (W ∘ terminalPhysicalPoint) p = forwardScalarOperator a W (terminalPhysicalPoint p) := by
  rw [transportedForwardOperator_apply, forwardScalarOperator]
  simp only [matrixContraction, Fin.sum_univ_one, fullKineticCoefficientAt,
    evolutionCoefficient, vecDot, identityDrift]
  change kineticTimeDerivative W (terminalPhysicalPoint p) +
      a (p.velocity 0) (p.position 0) *
        kineticVelocityHessian W (terminalPhysicalPoint p) 0 0 +
      p.position 0 * kineticPositionGradient W (terminalPhysicalPoint p) 0 = _
  dsimp only [terminalPhysicalPoint]
  ring

/-- A nonnegative supersolution bounds compact-data classical terminal solutions.
The bounded-above difference uses the proved epsilon-Lyapunov comparison. -/
theorem terminal_polynomial_comparison (hlam : 0 < lam)
    (A : SmoothAutonomous lam Lam) (tau : ℝ)
    (F : BoundedBorel (EvolutionAmbientState 1)) (u W : Point → ℝ)
    (hu : IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0)
      (evolutionCoefficient A.a) (identityDrift 1) tau F u)
    (hc : Continuous W) (hr : ∀ p, IsSliceRegularAt W p)
    (hn : ∀ p, p.time ≤ tau → 0 ≤ W p)
    (hop : ∀ p, p.time ≤ tau →
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) W p ≤ 0)
    (ht : ∀ p, p.time = tau → F (p.position, p.velocity) ≤ W p)
    (p0 : Point) (hp0 : p0.time ≤ tau) : u p0 ≤ W p0 := by
  have hΩ := isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible
  have hs : ∀ p ∈ movingClosedSlab autonomousWholeDomain (fun _ => 0) p0.time tau,
      p ∈ evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) tau :=
    fun _ hp => ⟨hp.2.1, hp.2.2⟩
  have hus := (isClassicalViscousTerminalSolution_zero_iff _ _ _ _ _ _ _).2 hu
  have hreg (p : Point) (hp : p ∈ movingActiveSlab autonomousWholeDomain
      (fun _ => 0) p0.time tau) : IsSliceRegularAt u p :=
    hus.isSliceRegularAt hΩ continuous_const ⟨hp.2.1, hp.2.2⟩
  obtain ⟨C, -, hC⟩ := hu.1
  have h := growth_comparison hΩ continuous_const hlam (evolutionCoefficient_bounds A)
    (identityDrift_bounds 1).1 (le_refl 0) zero_le_one
    (a := p0.time) (T := tau) (u := fun p => u p - W p)
    ⟨C, fun p hp => by
      have hb := hC p (hs p hp)
      have hh := hn p hp.2.1
      linarith [le_abs_self (u p)]⟩
    ((hu.2.1.mono hs).sub hc.continuousOn)
    (fun p hp => (hreg p hp).sub (hr p))
    (fun p hp => by
      rw [viscousTransportedOperator_sub (hreg p hp) (hr p),
        viscousTransportedOperator_zero, hu.2.2.2.1 p ⟨hp.2.1, hp.2.2⟩,
        viscousTransportedOperator_zero]
      linarith [hop p hp.2.1.le])
    (fun p hp htime => by
      rw [hu.2.2.2.2.1 p ⟨htime, by simpa only [← htime] using hp.2.2⟩]
      exact sub_nonpos.mpr (ht p htime))
    (fun p _ hf => by
      change p.position ∈ frontier (movingDomain (wholeSpace 1) (fun _ => 0) p.time) at hf
      rw [movingDomain_wholeSpace, frontier_univ] at hf
      exact False.elim hf)
  have hm : p0 ∈ movingClosedSlab autonomousWholeDomain (fun _ => 0) p0.time tau :=
    ⟨le_rfl, hp0, by
      change p0.position ∈ closure (movingDomain (wholeSpace 1) (fun _ => 0) p0.time)
      rw [movingDomain_wholeSpace, closure_univ]; trivial⟩
  exact sub_nonpos.mp (h p0 hm)

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
