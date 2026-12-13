module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionVisitsStatement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Occupation controls the remaining killed mass

Source: companion paper, Corollary 8.4. The estimate is derived by integrating the actual
nonincreasing remaining mass; no survival or restart estimate is assumed.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov
open SectionTwo
open scoped ENNReal

/-- Green occupation over a finite interval dominates its length times the final mass. -/
theorem stripSurvivingMass_mul_time_le_green {lam Lam}
    (A : SmoothAutonomous lam Lam) H E
    (hE : IsStripEvolution A H E) T e :
    ENNReal.ofReal (T - e.1.time) *
      ENNReal.ofReal (stripSurvivingMass H E e.1.time T
        (WithTop.coe_lt_coe.mp e.2.1).le (stripPoleState H T e)) ≤
      stripGreenOfKernel H E.2 T e univ := by
  let dt := T - e.1.time
  have hdt := sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)
  let z := stripPoleState H T e
  let m := stripSurvivingMass H E e.1.time T (WithTop.coe_lt_coe.mp e.2.1).le z
  have hact := stripGreenOfKernel_spec H E.2 T e (fun _ => 1) measurable_const
  simp only [lintegral_one] at hact
  change stripGreenOfKernel H E.2 T e univ =
    _ at hact
  rw [hact]
  have hc : ENNReal.ofReal dt * ENNReal.ofReal m =
      ∫⁻ _tau : ElapsedTime (ENNReal.ofReal dt), ENNReal.ofReal m
        ∂elapsedVolume (ENNReal.ofReal dt) := by
    rw [lintegral_const, elapsedVolume_univ dt hdt, mul_comm]
  rw [hc]
  apply lintegral_mono
  intro tau
  have htau := (ENNReal.ofReal_lt_ofReal_iff hdt).mp tau.2.2
  have hst : e.1.time ≤ e.1.time + tau.1 := le_add_of_nonneg_right tau.2.1.le
  have hun := congrArg (· univ) (E.2.map_fiberKernel_eq_master (intervalDomain_measurable H)
    e.1.time (e.1.time + tau.1) hst z)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at hun
  apply (ENNReal.ofReal_le_ofReal (stripSurvivingMass_antitone A H E hE e.1.time
    (e.1.time + tau.1) T hst (by linarith) z)).trans
  rw [stripSurvivingMass_eq_kernel_mass A H E hE e.1.time
    (e.1.time + tau.1) hst z, ENNReal.ofReal_toReal
    ((E.2.fiberKernel_mass_le_one (intervalDomain_measurable H)
      e.1.time (e.1.time + tau.1) hst z).trans_lt ENNReal.one_lt_top).ne]
  exact hun.le

/-! # Uniform half-mass time for the actual active killed evolution

Source: companion paper, Corollary 8.4 (survival decay). The time is twice the uniform
quadratic occupation bound, independently of coefficient derivatives and poles.
-/

/-- Twice the uniform quadratic occupation time of the clock's active interval. -/
def activeHalfMassTime (lam : ℝ) (c : Clock) : ℝ := 9 * c.r ^ 2 / (16 * lam)

section
variable {lam : ℝ} (hlam : 0 < lam)
include hlam

/-- Positive ellipticity and radius give a strictly positive half-mass time. -/
theorem activeHalfMassTime_pos c :
    0 < activeHalfMassTime lam c := by
  unfold activeHalfMassTime
  have hr := c.positive
  positivity

/-- Every active pole has the same uniform upper bound on quadratic occupation. -/
theorem active_quadratic_occupation_le c
    v :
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

/-- The actual killed kernel has lost at least half its mass at this common elapsed time. -/
theorem active_survival_half_mass
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c s
    z :
    let D := activeHalfMassTime lam c
    stripSurvivingMass c.activeInterval (stripEvolution hlam hLam A c.activeInterval)
      s (s + D) (le_add_of_nonneg_right (activeHalfMassTime_pos hlam c).le) z ≤ 1 / 2 := by
  let D := activeHalfMassTime lam c
  have hD := activeHalfMassTime_pos hlam c
  let E := stripEvolution hlam hLam A c.activeInterval
  have hE := stripEvolution_spec hlam hLam A c.activeInterval
  let p : Point := ⟨s, z.1.2, z.1.1⟩
  let e : StripPole c.activeInterval (s + D) :=
    ⟨p, WithTop.coe_lt_coe.mpr (lt_add_of_pos_right s hD), by
      have hh := z.2.1
      apply PDE.mem_translateSet_iff_sub_mem.mp at hh
      simpa [p, sub_zero, intervalDomain, PDE.mem_oneDimensionalAxisBox_iff, PDE.vecOneCoordinate,
        Interval.carrier] using hh⟩
  have hz : stripPoleState c.activeInterval (s + D) e = z := Subtype.ext rfl
  have hb := (stripSurvivingMass_mul_time_le_green A c.activeInterval E hE (s + D) e).trans ((stripGreen_finite_quadratic_mass hlam hLam A c.activeInterval
    (s + D) e).trans
    (ENNReal.ofReal_le_ofReal (active_quadratic_occupation_le hlam c (p.velocity 0))))
  change ENNReal.ofReal (s + D - s) *
      ENNReal.ofReal (stripSurvivingMass c.activeInterval E s (s + D) _
        (stripPoleState c.activeInterval (s + D) e)) ≤ _ at hb
  rw [hz, add_sub_cancel_left] at hb
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le,
    ENNReal.toReal_ofReal (stripSurvivingMass_bounds A c.activeInterval E hE s (s + D)
      (le_add_of_nonneg_right hD.le) z).1, ENNReal.toReal_ofReal (by positivity)] at hr
  nlinarith only [hr, hD]

open ProbabilityTheory

/-! # Finite mixtures of the actual all-time active Green family

Source: companion paper, Corollary 8.4 (mixture density). This module proves finite mass,
absolute continuity and density existence. The quantitative Lq norm estimate is
a separate step, not a premise or a conclusion of these measure lemmas.
-/

/-- The all-time active Green kernel is uniformly finite by the quadratic occupation bound. -/
theorem mixtureActiveGreenKernel_isFiniteKernel
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c :
    IsFiniteKernel (enlargedActiveGreenKernel hlam hLam A c) := by
  classical
  refine ⟨ENNReal.ofReal (activeHalfMassTime lam c / 2), ENNReal.ofReal_lt_top, ?_⟩
  intro e
  change (if he : e.velocity 0 ∈ c.active then
    stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c e he)
      else 0) univ ≤ _
  split
  · rename_i he
    exact (stripGreen_quadratic_mass hlam hLam A c.activeInterval ⊤
      (densityClockPole c e he)).trans
        (ENNReal.ofReal_le_ofReal (active_quadratic_occupation_le hlam c (e.velocity 0)))
  · exact zero_le

/-- A finite starting measure gives a finite all-time Green mixture. -/
theorem enlargedActiveGreen_isFiniteMeasure
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c nu [IsFiniteMeasure nu] :
    IsFiniteMeasure (enlargedActiveGreen hlam hLam A c nu) := by
  unfold enlargedActiveGreen
  have := mixtureActiveGreenKernel_isFiniteKernel hlam hLam A c
  infer_instance

/-! # Uniform conjugate-test bounds for the actual Green mixture

Source: companion paper, Corollary 8.4. The one-pole estimate is integrated against the actual Borel
family. No joint measurability of arbitrarily chosen pole densities is asserted.
-/

/-- The one-pole density estimate bounds every positive bounded conjugate test uniformly. -/
theorem mixture_density_conjugate_tests
    {lam Lam} hlam hLam
    q p (hpq : q.HolderConjugate p) (hq2 : q < (3 : ℝ) / 2) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) c
      nu [IsFiniteMeasure nu] (f : BoundedBorel Point),
      MemLp f (ENNReal.ofReal p) volume → (∀ z, 0 ≤ f z) →
      (∫ z, f z ∂enlargedActiveGreen hlam hLam A c nu) ≤
        C * c.r ^ (6 / q - 4) * (eLpNorm f (ENNReal.ofReal p) volume).toReal *
          (nu univ).toReal := by
  obtain ⟨C, hC, hc⟩ := one_sign_pole_density hlam hLam q hpq.lt hq2
  refine ⟨C, hC, ?_⟩
  intro A c nu _ f hfp hfn
  classical
  let K := enlargedActiveGreenKernel hlam hLam A c
  let L := C * c.r ^ (6 / q - 4) * (eLpNorm f (ENNReal.ofReal p) volume).toReal
  have hL : 0 ≤ L := mul_nonneg
    (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _)) ENNReal.toReal_nonneg
  have : IsFiniteKernel K := mixtureActiveGreenKernel_isFiniteKernel hlam hLam A c
  have hpoint : ∀ e, (∫ z, f z ∂K e) ≤ L := by
    intro e
    by_cases he : e.velocity 0 ∈ c.active
    · obtain ⟨g, hgm, hgn, hgd, hgb, _⟩ := hc A c e he
      have htest := abp_potential_holder volume _ g f hpq hgm hgn
        (Filter.Eventually.of_forall hfn) hgd (hgb.trans_lt ENNReal.ofReal_lt_top) hfp
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hgb).trans_eq
            (ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _))))
      change (∫ z, f z ∂(if hv : e.velocity 0 ∈ c.active then
        stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c e hv)
          else 0)) ≤ L
      rw [dite_eq_left he]
      exact htest
    · change (∫ z, f z ∂(if hv : e.velocity 0 ∈ c.active then
        stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c e hv)
          else 0)) ≤ L
      rw [dite_eq_right he, integral_zero_measure]
      exact hL
  have hfi : Integrable f (K ∘ₘ nu) := boundedBorel_integrable f _
  change (∫ z, f z ∂K ∘ₘ nu) ≤ _
  rw [nested_integral_bind nu K K.measurable f hfi]
  simpa [integral_const, smul_eq_mul, Measure.real, mul_comm] using integral_mono (by
    rw [Measure.comp_eq_comp_const_apply] at hfi
    exact hfi.integral_comp) (integrable_const L) hpoint

/-! # Iterating a uniform half-mass time

These internal kernel lemmas retain their literal uniform hypothesis. The active
survival theorem discharges it using the quadratic occupation calculation.
-/

/-- A geometric bound at half-mass times gives the source exponential estimate at every time. -/
theorem stripSurvivingMass_exp_of_half_mass
    {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (D : ℝ) (hD : 0 < D) (hhalf : ∀ s z, stripSurvivingMass H E s (s + D) (le_add_of_nonneg_right hD.le) z ≤ 1 / 2)
    (s t : ℝ) (ht : 0 ≤ t)
    z :
    stripSurvivingMass H E s (s + t) (le_add_of_nonneg_right ht) z ≤
      2 * Real.exp (-Real.log 2 * t / D) := by
  let n := Nat.floor (t / D)
  have hm := stripSurvivingMass_antitone A H E hE s (s + n * D) (s + t)
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hD.le))
      (add_le_add_right ((le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg ht hD.le))) s) z
  have hg :
    stripSurvivingMass H E s (s + n * D)
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hD.le)) z ≤
      (1 / 2) ^ n := by
    induction n with
    | zero =>
      simpa using
        (stripSurvivingMass_bounds A H E hE s s le_rfl z).2
    | succ n ih =>
      have htu : s + n * D ≤ s + (n + 1 : ℕ) * D := by
        bound
      have hm := stripSurvivingMass_le_mul_of_later_bound A H E hE s
        (s + n * D) (s + (n + 1 : ℕ) * D) (1 / 2)
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hD.le)) htu (by
          intro w
          have hs := hhalf (s + n * D) w
          have heq :=
                congrArg (fun u =>
                  E.1 (s + n * D) u.1 u.2 1 w)
                  (show (⟨s + (n + 1 : ℕ) * D, htu⟩ : {u : ℝ // s + n * D ≤ u}) =
                    ⟨s + n * D + D, le_add_of_nonneg_right hD.le⟩ from Subtype.ext (by
                      push_cast
                      ring))
          rw [heq]
          exact hs) z
      exact hm.trans (by simpa [pow_succ, mul_comm] using
        mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : (1 / 2 : ℝ) ^ n = Real.exp (-Real.log 2 * n) := by
    rw [mul_comm, Real.exp_nat_mul,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp
  have hx : -Real.log 2 * n ≤ Real.log 2 + -Real.log 2 * t / D := by
    have hh := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (t / D)).le hlog.le
    have heq : Real.log 2 * (t / D) = Real.log 2 * t / D := by ring
    rw [heq] at hh
    rw [mul_add, mul_one] at hh
    rw [neg_mul, neg_mul, neg_div]
    linarith only [hh]
  calc
    _ ≤ (1 / 2 : ℝ) ^ n := hm.trans hg
    _ = Real.exp (-Real.log 2 * n) := he
    _ ≤ Real.exp (Real.log 2 + -Real.log 2 * t / D) := Real.exp_le_exp.mpr hx
    _ = 2 * Real.exp (-Real.log 2 * t / D) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-! # Exponential survival decay in the active velocity interval

Source: companion paper, Corollary 8.4 (survival decay). Constants precede coefficients,
clocks and poles. Only the evolution existence hypotheses remain.
-/

/-- The literal remaining killed mass from an interior active pole at nonnegative elapsed time. -/
def activeSurvivingMass {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
    (he : e.velocity 0 ∈ c.active) (t : ℝ) (ht : 0 ≤ t) : ℝ :=
  stripSurvivingMass c.activeInterval (stripEvolution hlam hLam A c.activeInterval)
    e.time (e.time + t) (le_add_of_nonneg_right ht)
    (stripPoleState c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩)

/-! # The actual remaining terminal measure for a tail restart

Source: companion paper, Corollary 8.4 (restarted tail). The measure is placed on
the absolute restart-time slice and retains every interior active velocity.
-/

/-- Put a native terminal state on its physical absolute-time slice. -/
def activeRestartPoint (H : Interval) (s : ℝ)
    (w : EvolutionState (intervalDomain H) (fun _ => 0) s) : Point :=
  ⟨s, w.1.2, w.1.1⟩

/-- Restoring physical coordinates on a fixed time slice is measurable. -/
theorem measurable_activeRestartPoint H s :
    Measurable (activeRestartPoint H s) := (KineticPoint.measurable_equivProd_symm 1).comp
    (measurable_const.prodMk
      ((measurable_snd.comp measurable_subtype_coe).prodMk
        (measurable_fst.comp measurable_subtype_coe)))

section
variable {lam Lam : ℝ}

/-- The surviving terminal measure, restored to the source's physical spacetime coordinates. -/
def activeRestartMeasure (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
    (he : e.velocity 0 ∈ c.active) (t : ℝ) (ht : 0 ≤ t) : Measure Point :=
  ((stripEvolution hlam hLam A c.activeInterval).2.fiberKernel
    (intervalDomain_measurable c.activeInterval) e.time (e.time + t)
    (le_add_of_nonneg_right ht)
    (stripPoleState c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩)).map
      (activeRestartPoint c.activeInterval (e.time + t))

/-- The mass of the remaining terminal measure is exactly the surviving killed mass. -/
theorem activeRestartMeasure_mass hlam hLam
    (A : SmoothAutonomous lam Lam) c e
    he t ht :
    activeRestartMeasure hlam hLam A c e he t ht univ =
      ENNReal.ofReal (activeSurvivingMass hlam hLam A c e he t ht) := by
  let E := stripEvolution hlam hLam A c.activeInterval
  let z := stripPoleState c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩
  change (Measure.map (activeRestartPoint c.activeInterval (e.time + t))
    (E.2.fiberKernel (intervalDomain_measurable c.activeInterval)
      e.time (e.time + t) (le_add_of_nonneg_right ht) z)) univ =
    ENNReal.ofReal (stripSurvivingMass c.activeInterval E
      e.time (e.time + t) (le_add_of_nonneg_right ht) z)
  rw [Measure.map_apply (measurable_activeRestartPoint _ _) MeasurableSet.univ,
    preimage_univ, stripSurvivingMass_eq_kernel_mass A c.activeInterval E
      (stripEvolution_spec hlam hLam A c.activeInterval)
      e.time (e.time + t) (le_add_of_nonneg_right ht) z]
  simp

end

/-! # Exact translation of the positive elapsed-time measure -/

/-- Shift a positive elapsed time by a nonnegative restart delay. -/
def tailElapsedShift (t : ℝ) (ht : 0 ≤ t) (tau : ElapsedTime ⊤) : ElapsedTime ⊤ :=
  ⟨t + tau.1, add_pos_of_nonneg_of_pos ht tau.2.1, ENNReal.ofReal_lt_top⟩

/-- The restart translation is Borel. -/
theorem measurable_tailElapsedShift t ht :
    Measurable (tailElapsedShift t ht) :=
  (measurable_const.add measurable_subtype_coe).subtype_mk

/-- Translation gives precisely the strict later-time restriction of elapsed Lebesgue measure. -/
theorem tailElapsedShift_map t ht :
    (elapsedVolume ⊤).map (tailElapsedShift t ht) =
      (elapsedVolume ⊤).restrict {tau | t < tau.1} := by
  ext B hB
  have hm : MeasurableSet {tau : ElapsedTime ⊤ | t < tau.1} :=
    measurable_subtype_coe measurableSet_Ioi
  rw [Measure.map_apply (measurable_tailElapsedShift t ht) hB,
    elapsedVolume_apply _ _ ((measurable_tailElapsedShift t ht) hB),
    Measure.restrict_apply hB, elapsedVolume_apply _ _ (hB.inter hm)]
  have he : Subtype.val '' (B ∩ {tau | t < tau.1}) =
      (t + ·) ''
        (Subtype.val '' (tailElapsedShift t ht ⁻¹' B)) := by
    ext x
    constructor
    · rintro ⟨tau, ⟨hBtau, httau⟩, rfl⟩
      let a : ElapsedTime ⊤ := ⟨tau.1 - t, sub_pos.mpr httau, ENNReal.ofReal_lt_top⟩
      have ha : tailElapsedShift t ht a = tau := Subtype.ext (by
        dsimp [a, tailElapsedShift]
        ring)
      refine ⟨a.1, ⟨a, ?_, rfl⟩, by ring⟩
      simp [*]
    · rintro ⟨x, ⟨tau, hBtau, rfl⟩, rfl⟩
      exact ⟨tailElapsedShift t ht tau, ⟨hBtau, by
        change t < t + tau.1; linarith [tau.2.1]⟩, rfl⟩
  rw [he]
  simp

/-! # Restart of the actual physical transition action -/

/-- Killed-kernel composition restarts every measurable nonnegative physical terminal test. -/
theorem tailRestart_master_lintegral {lam Lam}
    (A : SmoothAutonomous lam Lam) H E
    (hE : IsStripEvolution A H E) (s r u : ℝ) hsr (hru : r ≤ u)
    z
    (F : Point → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F ⟨u, w.2, w.1⟩ ∂E.2.master ⟨(s, u, z.1), hsr.trans hru, z.2⟩) =
      ∫⁻ a, ∫⁻ w, F ⟨u, w.2, w.1⟩
        ∂E.2.master ⟨(r, u, a.1), hru, a.2⟩
        ∂E.2.fiberKernel (intervalDomain_measurable H) s r hsr z := by
  have hG : Measurable (fun w : EvolutionAmbientState 1 => F ⟨u, w.2, w.1⟩) :=
    hF.comp ((KineticPoint.measurable_equivProd_symm 1).comp
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
  change (∫⁻ w, F ⟨u, w.2, w.1⟩ ∂E.2.master
    (evolutionQueryOfState (intervalDomain H) (fun _ => 0) s u (hsr.trans hru) z)) = _
  rw [← E.2.map_fiberKernel_eq_master (intervalDomain_measurable H)
    s u (hsr.trans hru) z, lintegral_map hG measurable_subtype_coe,
    hE.2.2.2 s r u hsr hru]
  refine (Kernel.lintegral_comp _ _ z
    (g := fun a : EvolutionState (intervalDomain H) (fun _ => 0) u =>
      F ⟨u, a.1.2, a.1.1⟩)
    (hG.comp measurable_subtype_coe)).trans ?_
  apply lintegral_congr
  intro a
  change _ = (∫⁻ w, F ⟨u, w.2, w.1⟩ ∂E.2.master
    (evolutionQueryOfState (intervalDomain H) (fun _ => 0) r u hru a))
  rw [← E.2.map_fiberKernel_eq_master (intervalDomain_measurable H) r u hru a, lintegral_map hG measurable_subtype_coe]

/-! # Native-state Green restart action -/

section
variable (H : Interval) (r : ℝ)

/-- Restore a native state as a valid infinite-horizon pole. -/
def tailRestartPole
    (a : EvolutionState (intervalDomain H) (fun _ => 0) r) : StripPole H ⊤ :=
  ⟨activeRestartPoint H r a, WithTop.coe_lt_top _, by
    have ha := PDE.mem_translateSet_iff_sub_mem.mp a.2.1
    simpa only [activeRestartPoint, sub_zero, intervalDomain,
      PDE.mem_oneDimensionalAxisBox_iff, PDE.vecOneCoordinate, Interval.carrier] using ha⟩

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

/-! # Density norm bounds from bounded Borel conjugate tests

This reusable duality step has no kinetic analytic assumptions. Its test premise
is discharged by integration of the proved one-pole estimate in the consumer.
-/

/-- Bounded conjugate tests give a sharp measurable nonnegative density with its Lq norm. -/
theorem mixture_density_bound_of_bounded_tests {E}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m mu : Measure E)
    [m.IsAddHaarMeasure] [IsFiniteMeasure mu] q C (hq : 1 < q) (hC : 0 ≤ C)
    (htest : ∀ f : BoundedBorel E,
      MemLp f (ENNReal.ofReal (q / (q - 1))) m → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂mu) ≤ C * (eLpNorm f (ENNReal.ofReal (q / (q - 1))) m).toReal) :
    ∃ g, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      mu = m.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      MemLp g (ENNReal.ofReal q) m ∧ (eLpNorm g (ENNReal.ofReal q) m).toReal ≤ C := by
  obtain ⟨_, g, hgm, hgn, hgi, hgp, hgb, _, hpair⟩ :=
    Occupation.exists_density_of_smooth_tests m mu isOpen_univ (by simp) hq hC (by
      intro f hf hfc _ hfn
      obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf.continuous
      simpa using
        htest ⟨f, hf.continuous.measurable, max M 0,
          le_max_right _ _, fun x => (hM x).trans (le_max_left M 0)⟩ (hf.continuous.memLp_of_hasCompactSupport hfc) hfn)
  simp only [Measure.restrict_univ] at hgi hgp hgb hpair
  exact ⟨g, hgm, hgn, by
      ext B hB
      have he := by
        have hh := hpair (B.indicator (fun _ => 1))
        have hi : (fun x => B.indicator (fun _ => 1) x * g x) = B.indicator g := by
          funext x
          by_cases hx : x ∈ B
          · simp [indicator_of_mem hx, one_mul]
          · simp [indicator_of_notMem hx, zero_mul]
        rw [hi] at hh
        simpa [integral_indicator hB, integral_const, smul_eq_mul, mul_one, Measure.real,
          Measure.restrict_apply, Measure.restrict_apply, univ_inter] using hh
      calc
        mu B = ENNReal.ofReal (mu B).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top mu B)).symm
        _ = ENNReal.ofReal (∫ x in B, g x ∂m) := congrArg ENNReal.ofReal he.symm
        _ = ∫⁻ x in B, ENNReal.ofReal (g x) ∂m :=
          ofReal_integral_eq_lintegral_ofReal hgi.restrict
            (Filter.Eventually.of_forall hgn)
        _ = _ := (withDensity_apply (fun x => ENNReal.ofReal (g x)) hB).symm, hgp, hgb⟩

/-! # Transport of density estimates through kinetic coordinates -/

/-- A measurable coordinate map commutes with multiplication by a pulled-back density. -/
theorem mixture_map_withDensity {X Y} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) (f : X → Y) (hf : Measurable f) w
    (hw : Measurable w) :
    (m.withDensity (w ∘ f)).map f = (m.map f).withDensity w := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg hf]
  change (∫⁻ x, (g ∘ f) x ∂m.withDensity (w ∘ f)) = _
  rw [lintegral_withDensity_eq_lintegral_mul m (hw.comp hf) (hg.comp hf),
    lintegral_withDensity_eq_lintegral_mul (m.map f) hw hg,
    lintegral_map (hw.mul hg) hf]
  rfl

/-! # The quantitative density bound for the actual enlarged Green mixture

Source: companion paper, Corollary 8.4. Constants precede the coefficient, clock and pole measure.
-/

/-! # Exact Green restart from the surviving terminal measure -/

/-- Every strict Green tail equals the actual native terminal mixture of restarted Greens. -/
theorem tailRestart_green_identity {lam Lam}
    (A : SmoothAutonomous lam Lam) H E
    (hE : IsStripEvolution A H E) e (t : ℝ) (ht : 0 ≤ t) :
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
  apply Measure.ext_of_lintegral
  intro F hF
  have hL : MeasurableSet {p : Point | e.1.time + t < p.time} :=
    continuous_time.measurable measurableSet_Ioi
  rw [← lintegral_indicator hL,
    stripGreenOfKernel_spec H E.2 ⊤ e _ (hF.indicator hL)]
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
      simp [elapsedPhysicalPoint, hh, hh']
    · have hh' : ¬e.1.time + t < e.1.time + tau.1 := by simpa using hh
      simp [elapsedPhysicalPoint, hh, hh']
  change (∫⁻ tau, (fun tau : ElapsedTime ⊤ => ∫⁻ w,
    {p : Point | e.1.time + t < p.time}.indicator F
      (elapsedPhysicalPoint e.1.time (tau, w))
      ∂E.2.master (elapsedQuery e.1.time z tau)) tau ∂elapsedVolume ⊤) = _
  rw [heq, lintegral_indicator (show MeasurableSet {tau : ElapsedTime ⊤ | t < tau.1}
      from measurable_subtype_coe measurableSet_Ioi),
    ← tailElapsedShift_map t ht, lintegral_map (show Measurable (fun tau => ∫⁻ w, F (elapsedPhysicalPoint e.1.time (tau, w)) ∂E.2.master (elapsedQuery e.1.time z tau)) from by
        let k := elapsedKernel E.2 e.1.time ⊤
        have : IsFiniteKernel k := by dsimp [k, elapsedKernel]; infer_instance
        exact ((hF.comp ((measurable_elapsedPhysicalPoint e.1.time ⊤).comp
          (measurable_fst.snd.prodMk measurable_snd))).lintegral_kernel_prod_right' (κ := k)).comp
          (measurable_const.prodMk measurable_id)) (measurable_tailElapsedShift t ht)]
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
    have htau : e.1.time + (t + tau.1) = r + tau.1 := by ring
    simpa only [elapsedPhysicalPoint, tailElapsedShift, elapsedQuery, htau,
      tailRestartQuery, nu] using hh
  rw [hc, show (∫⁻ tau, ∫⁻ a, ∫⁻ w, F ⟨r + tau.1, w.2, w.1⟩ ∂E.2.master (tailRestartQuery H r (tau, a)) ∂nu ∂elapsedVolume ⊤) = ∫⁻ a, ∫⁻ p, F p ∂stripGreenOfKernel H E.2 ⊤ (tailRestartPole H r a) ∂nu from by
      let k := E.2.master.comap (tailRestartQuery H r) (measurable_tailRestartQuery H r)
      have : IsFiniteKernel k := by infer_instance
      rw [lintegral_lintegral_swap ((hF.comp ((KineticPoint.measurable_equivProd_symm 1).comp
        ((measurable_const.add
          (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_snd.snd.prodMk measurable_snd.fst)))).lintegral_kernel_prod_right' (κ := k)).aemeasurable]
      apply lintegral_congr
      intro a
      rw [stripGreenOfKernel_spec H E.2 ⊤ (tailRestartPole H r a) F hF,
        stripPoleState]
      rfl]
  exact (Measure.lintegral_bind ((Measure.measurable_measure.mpr (stripGreenOfKernel_infinite_measurable_apply H E.2)).comp
      (measurable_activeRestartPoint H r).subtype_mk).aemeasurable hF.aemeasurable).symm

/-! # Physical restart identity for the actual active all-time Green family -/

/-- The strict one-pole tail is exactly the enlarged Green mixture of surviving terminal mass. -/
theorem active_tail_restart_identity_strict
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) c e
    he t ht :
    (stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c e he)).restrict
      {p | e.time + t < p.time} =
        enlargedActiveGreen hlam hLam A c
          (activeRestartMeasure hlam hLam A c e he t ht) := by
  classical
  let H := c.activeInterval
  let E := stripEvolution hlam hLam A H
  let ep := densityClockPole c e he
  let nu := E.2.fiberKernel (intervalDomain_measurable H) e.time (e.time + t)
    (le_add_of_nonneg_right ht) (stripPoleState H ⊤ ep)
  let K := enlargedActiveGreenKernel hlam hLam A c
  have hh := tailRestart_green_identity A H E
    (stripEvolution_spec hlam hLam A H) ep t ht
  change (stripGreenOfKernel H E.2 ⊤ ep).restrict {p | e.time + t < p.time} =
    _ at hh
  change _ =
    (nu.map (activeRestartPoint H (e.time + t))).bind K
  rw [nested_bind_map nu _ (measurable_activeRestartPoint H (e.time + t)) K K.measurable]
  refine hh.trans ?_
  congr 1
  funext a
  change _ = (if hv : (activeRestartPoint H (e.time + t) a).velocity 0 ∈ c.active then
    stripGreen hlam hLam A H ⊤
      (densityClockPole c (activeRestartPoint H (e.time + t) a) hv) else 0)
  split
  · rfl
  · rename_i hn
    exact (hn (tailRestartPole H (e.time + t) a).2.2).elim

/-! # Quantitative density tails from the genuine terminal restart -/

section
variable {X : Type*} [MeasurableSpace X] (m : Measure X) [SigmaFinite m] (f g : X → ℝ)
  (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
include hf hg hf0 hg0

/-- A restarted density bounds the restriction of the original density, independently of choices. -/
theorem mixture_density_restrict_bound L
    (hL : MeasurableSet L) p (hgp : MemLp g p m)
    (he : (m.withDensity (fun x => ENNReal.ofReal (f x))).restrict L =
      m.withDensity (fun x => ENNReal.ofReal (g x))) :
    MemLp f p (m.restrict L) ∧ eLpNorm f p (m.restrict L) ≤ eLpNorm g p m := by
  have hh := congrArg (·.restrict L) he
  rw [Measure.restrict_restrict hL, inter_self,
    restrict_withDensity hL, restrict_withDensity hL] at hh
  have ha : f =ᵐ[m.restrict L] g := by
    filter_upwards [(withDensity_eq_iff_of_sigmaFinite
      hf.ennreal_ofReal.aemeasurable hg.ennreal_ofReal.aemeasurable).mp hh] with x hx
    simp_all
  exact ⟨(eLpNorm_congr_ae ha).trans_lt (hgp.restrict L),
    (eLpNorm_congr_ae ha).le.trans (eLpNorm_restrict_le g p m L)⟩

end

/-- One fixed one-pole density has the uniform exponential Lq tail at every delay. -/
theorem active_density_tail
    {lam Lam} hlam hLam
    q (hq : 1 < q) (hq2 : q < 3 / 2) :
    ∃ C c₀, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      c e he,
      ∃ G, enlargedIsDensityOn
        (stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c e he))
        (densityClockStrip c e) G ∧ ∀ t, 0 ≤ t →
        MemLp G (ENNReal.ofReal q)
          (volume.restrict {p | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active}) ∧
        (eLpNorm G (ENNReal.ofReal q)
          (volume.restrict {p | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active})).toReal ≤
          C * Real.exp (-c₀ * t / c.r ^ 2) * c.r ^ (6 / q - 4) := by
  obtain ⟨C, hC1, ht⟩ :=
    mixture_density_conjugate_tests hlam hLam q _ ((Real.holderConjugate_iff_eq_conjExponent hq).2 rfl) hq2
  let C1 := C
  have hm : ∀ A c nu [IsFiniteMeasure nu], ∃ g, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ enlargedActiveGreen hlam hLam A c nu = volume.withDensity (fun x => ENNReal.ofReal (g x)) ∧ MemLp g (ENNReal.ofReal q) volume ∧ (eLpNorm g (ENNReal.ofReal q) volume).toReal ≤ C1 * c.r ^ (6 / q - 4) * (nu Set.univ).toReal := by
    intro A c nu _
    let mu := enlargedActiveGreen hlam hLam A c nu
    have : IsFiniteMeasure mu := enlargedActiveGreen_isFiniteMeasure hlam hLam A c nu
    suffices htest : ∀ f : BoundedBorel (KineticPoint 1), MemLp f (ENNReal.ofReal (q / (q - 1))) volume → (∀ x, 0 ≤ f x) → (∫ x, f x ∂mu) ≤ ((C * c.r ^ (6 / q - 4) * (nu Set.univ).toReal)) * (eLpNorm f (ENNReal.ofReal (q / (q - 1))) volume).toReal by
      let C₀ := (C * c.r ^ (6 / q - 4) * (nu Set.univ).toReal)
      let F := KineticPoint.equivProd 1
      have hm := KineticPoint.measurable_equivProd 1
      have hp : MeasurePreserving F volume volume :=
        KineticPoint.measurePreserving_equivProd 1
      have he : MeasurableEmbedding F := (KineticPoint.homeomorphProd 1).measurableEmbedding
      have : (volume : Measure (PDE.Vec 1 × PDE.Vec 1)).IsAddHaarMeasure :=
        Measure.prod.instIsAddHaarMeasure volume volume
      have : (volume : Measure (ℝ × (PDE.Vec 1 × PDE.Vec 1))).IsAddHaarMeasure :=
        Measure.prod.instIsAddHaarMeasure volume volume
      obtain ⟨g, hgm, hgn, hgd, hgp, hgb⟩ :=
        mixture_density_bound_of_bounded_tests volume (mu.map F) q C₀ hq (mul_nonneg (mul_nonneg hC1.le (Real.rpow_nonneg c.positive.le _)) ENNReal.toReal_nonneg) (by
          intro f hfp hfn
          have hh := htest (f.pullback F hm) (hfp.comp_measurePreserving hp)
            (fun x => hfn (F x))
          change (∫ x, f (F x) ∂mu) ≤ C₀ *
            (eLpNorm ((↑f) ∘ F) (ENNReal.ofReal (q / (q - 1))) volume).toReal at hh
          rw [he.integral_map]
          simpa only [eLpNorm_comp_measurePreserving hfp.aestronglyMeasurable hp] using hh)
      refine ⟨g ∘ F, hgm.comp hm, fun x => hgn (F x), ?_,
        hgp.comp_measurePreserving hp, ?_⟩
      · apply he.map_injective
        change mu.map F = (volume.withDensity ((fun x => ENNReal.ofReal (g x)) ∘ F)).map F
        rw [mixture_map_withDensity volume F hm _ hgm.ennreal_ofReal, hp.map_eq]
        exact hgd
      · simpa only [eLpNorm_comp_measurePreserving hgp.aestronglyMeasurable hp] using hgb
    intro f hfp hfn
    simpa only [mul_assoc, mul_comm, mul_left_comm] using ht A c nu f hfp hfn
  obtain ⟨C, c₀, hC2, hc₀, hb⟩ :
    ∃ C c₀, 0 < C ∧ 0 < c₀ ∧ ∀ A c
    e he t ht,
    activeSurvivingMass hlam hLam A c e he t ht ≤
      C * Real.exp (-c₀ * t / c.r ^ 2) := by
    refine ⟨2, 16 * lam * Real.log 2 / 9, by norm_num, by positivity, ?_⟩
    intro A c e he t ht
    have hb := stripSurvivingMass_exp_of_half_mass A c.activeInterval
      (stripEvolution hlam hLam A c.activeInterval)
      (stripEvolution_spec hlam hLam A c.activeInterval)
      (activeHalfMassTime lam c) (activeHalfMassTime_pos hlam c)
      (active_survival_half_mass hlam hLam A c) e.time t ht
      (stripPoleState c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩)
    have heq : -Real.log 2 * t / activeHalfMassTime lam c =
        -(16 * lam * Real.log 2 / 9) * t / c.r ^ 2 := by
      unfold activeHalfMassTime
      field_simp [hlam.ne', c.positive.ne']
    rw [heq] at hb
    exact hb
  let C2 := C
  have hs : ∀ A c e he t ht, activeRestartMeasure hlam hLam A c e he t ht univ ≤ ENNReal.ofReal (C2 * Real.exp (-c₀ * t / c.r ^ 2)) := by
    intro A c e he t ht
    rw [activeRestartMeasure_mass]
    exact ENNReal.ofReal_le_ofReal (hb A c e he t ht)
  obtain ⟨_, _, hp⟩ := one_sign_pole_density hlam hLam q hq hq2
  refine ⟨C1 * C2, c₀, mul_pos hC1 hC2, hc₀, ?_⟩
  intro A c e he
  obtain ⟨G, hGm, hG0, hGd, _, hGa⟩ := hp A c e he
  change _ =
    volume.withDensity (fun p => ENNReal.ofReal (G p)) at hGd
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  refine ⟨G, ⟨hGm, hG0, ?_⟩, ?_⟩
  · have hr := Measure.restrict_eq_self_of_ae_mem hGa
    exact hr.symm.trans ((congrArg (fun mu : Measure Point =>
      mu.restrict (densityClockStrip c e)) hGd).trans
        (restrict_withDensity ((continuous_time.measurable measurableSet_Ioi).inter
          (isOpen_Ioo.measurableSet.preimage
            ((continuous_apply 0).comp continuous_velocity).measurable)) (fun p => ENNReal.ofReal (G p))))
  · intro t ht
    let nu := activeRestartMeasure hlam hLam A c e he t ht
    have : IsFiniteMeasure nu :=
      (by
        constructor
        rw [activeRestartMeasure_mass]
        exact ENNReal.ofReal_lt_top)
    obtain ⟨g, hgm, hg0, hgd, hgp, hgb⟩ := hm A c nu
    have hed := (congrArg (fun mu : Measure Point =>
      mu.restrict {p | e.time + t ≤ p.time}) hGd).symm.trans ((show (stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c e he)).restrict {p | e.time + t ≤ p.time} = enlargedActiveGreen hlam hLam A c (activeRestartMeasure hlam hLam A c e he t ht) from by
          rw [← active_tail_restart_identity_strict]
          apply Measure.restrict_congr_set
          have hn : ∀ᵐ p ∂stripGreen hlam hLam A c.activeInterval ⊤
              (densityClockPole c e he), p.time ≠ e.time + t := by
            rw [ae_iff]
            simpa using
              (stripGreen_timeMarginal hlam hLam A c.activeInterval ⊤
                (densityClockPole c e he) {(e.time + t)} (measurableSet_singleton (e.time + t)))
          filter_upwards [hn] with p hp
          exact propext (le_iff_lt_or_eq.trans (or_iff_left hp.symm))).trans hgd)
    obtain ⟨hGp, hGn⟩ := mixture_density_restrict_bound volume G g hGm hgm hG0 hg0
      _ (continuous_time.measurable measurableSet_Ici) (ENNReal.ofReal q) hgp hed
    have hsub : ({p : Point | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active}) ⊆ {p : Point | e.time + t ≤ p.time} := fun _ h => h.1
    refine ⟨(hGp.mono_measure (Measure.restrict_mono hsub le_rfl)), ?_⟩
    have hb := mul_le_mul_of_nonneg_left
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs A c e he t ht)).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hC2.le (Real.exp_pos _).le)))
      (mul_nonneg hC1.le (Real.rpow_nonneg c.positive.le (6 / q - 4)))
    exact ((ENNReal.toReal_mono hgp.ne_top
      ((eLpNorm_mono_measure G (Measure.restrict_mono hsub le_rfl)).trans hGn)).trans hgb).trans (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hb)

/-- The literal restarted-tail statement follows from the genuine restart and density proofs. -/
theorem restartTailStatement_holds :
    RestartTailStatement := fun lam Lam hlam hLam q hq => active_density_tail hlam hLam q hq.1 hq.2

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
