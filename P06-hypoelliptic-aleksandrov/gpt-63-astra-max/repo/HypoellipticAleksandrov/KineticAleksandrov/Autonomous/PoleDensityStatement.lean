module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BelowFourBandStatement
public import HypoellipticAleksandrov.KineticAleksandrov.Interval.Green
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimate

/-! # The clock carries the actual physical closed strip to the normalized closed strip -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov
open SectionTwo TheoremA Evolution

/-- Each physical lateral face maps to its matching actual normalized Dirichlet face. -/
theorem clockSourcePotential_pullback_zero_faces
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (R T : ℝ) (hRT : R < T) (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆
        {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier}) (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0)
    p (hp : p.velocity 0 = c.activeInterval.lo ∨
      p.velocity 0 = c.activeInterval.hi) :
    clockSourcePotential hlam hLam A c e T f (sectionTwoPoint (c.map e p)) = 0 := by
  apply (clockSourcePotential_boundary hlam hLam A c e R T hRT f hfn hs hz).2
  change (p.velocity 0 - c.vbar) / c.r = -3 / 4 ∨
    (p.velocity 0 - c.vbar) / c.r = 3 / 4
  rcases hp with hp | hp
  · left
    rw [hp]
    dsimp [Clock.activeInterval]
    field_simp [ne_of_gt c.positive]
    ring
  · right
    rw [hp]
    dsimp [Clock.activeInterval]
    field_simp [ne_of_gt c.positive]
    ring

open Parabolic

/-! # Actual uniform-in-spacetime bounds for a physical clock test -/

/-- Restrict literal physical C112 regularity to a smaller set. -/
theorem clock_C112_mono {u : Point → ℝ} {D E : Set Point}
    (hu : IsKineticC112On u D) (hi : E ⊆ D) : IsKineticC112On u E :=
  ⟨hu.1.mono hi, fun p hp => hu.2.1 p (hi hp),
    fun p hp => hu.2.2.1 p (hi hp), fun p hp => hu.2.2.2.1 p (hi hp),
    hu.2.2.2.2.1.mono hi, hu.2.2.2.2.2.1.mono hi,
    hu.2.2.2.2.2.2.1.mono hi, hu.2.2.2.2.2.2.2.mono hi⟩

open Green
open scoped ENNReal NNReal

/-! # The actual normalized infinite Green measure of the position clock -/

/-- The starting state for the normalized killed evolution has normalized transported coordinate
  zero. -/
def clockInitialState (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    EvolutionState (intervalDomain clockNormalizedInterval) (fun _ => 0) 0 :=
  ⟨((fun _ => (e.velocity 0 - c.vbar) / c.r), fun _ => 0), by
    refine ⟨?_, mem_univ _⟩
    change (fun _ : Fin 1 => (e.velocity 0 - c.vbar) / c.r) ∈
      movingDomain (intervalDomain clockNormalizedInterval) (fun _ => 0) 0
    rw [mem_movingDomain_iff, sub_zero, intervalDomain, PDE.mem_oneDimensionalAxisBox_iff]
    exact (c.mem_active_iff (e.velocity 0)).mp he⟩

section
variable {lam Lam : ℝ}

/-- The normalized Green carrier measure is obtained from the actual, uniquely realized
  evolution. -/
def clockNativeGreen (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    Measure (GreenCarrier 1) :=
  greenMeasure (clockEvolution hlam hLam A c e).2 0 ⊤ (by simp)
    (Measure.dirac (clockInitialState c e he))

/-- The normalized physical Green measure uses the established elapsed-to-physical coordinate
  map. -/
def clockGreen (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    Measure Point :=
  (clockNativeGreen hlam hLam A c e he).map (elapsedPhysicalPoint 0)

/-- The actual normalized carrier measure has the exact canonical Green characterization. -/
theorem clockNativeGreen_spec hlam hLam
    (A : SmoothAutonomous lam Lam) c e he :
    IsGreenMeasure (clockEvolution hlam hLam A c e).2 0 ⊤
      (Measure.dirac (clockInitialState c e he))
      (clockNativeGreen hlam hLam A c e he) :=
  greenMeasure_spec _ 0 ⊤ (by simp) _

end

/-! # The actual finite physical Green test at a sufficiently late physical horizon -/

/-- A weighted compact normalized probe expressed in physical coordinates. -/
def clockWeightedProbe (c : Clock) (e : Point) (f : exitProbeSubmodule) : Point → ℝ :=
  fun p => |p.velocity 0| * exitProbePhysical f (c.map e p)

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (c : Clock) (e : Point) (R T U : ℝ) (hRT : R < T) (hU : e.time + 2 * c.r ^ 2 * R ≤ U)
  (ep : StripPole c.activeInterval (U : WithTop ℝ)) (hep : ep.1 = e) (f : exitProbeSubmodule)
  (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
  (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier})
  (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0)
include hRT hU hep hfn hs hz

/-- The literal full-test strip identity gives the weighted compact-probe integral.
All regularity, boundedness and the zero exit term are proved from the actual normalized solver. -/
theorem clock_weighted_test_finite :
    (∫ p, clockWeightedProbe c e f p ∂stripGreen hlam hLam A c.activeInterval U ep) =
      (|c.vbar| * c.r ^ 2) * clockSourcePotential hlam hLam A c e T f
        (sectionTwoPoint (c.map e e)) := by
  let u := (clockSourcePotential hlam hLam A c e T f ∘ sectionTwoPoint) ∘ c.map e
  have hreg := clock_C112_mono (by
      let h := clockSourcePotential hlam hLam A c e T f ∘ sectionTwoPoint
      let l : ℝ × PDE.Vec 1 × PDE.Vec 1 → Fin 3 → ℝ := fun q =>
        ![q.1, q.2.1 0, q.2.2 0]
      have hm : MapsTo (c.mapCoordinates e ∘ l)
          (KineticPoint.equivProd 1 '' {p : Point | p.velocity 0 ∈ c.active})
          {q : Fin 3 → ℝ | q 2 ∈ normalizedActive} := by
        rintro q ⟨p, hp, rfl⟩
        exact (c.mem_active_iff (p.velocity 0)).mp hp
      have hs := (clockSourcePotential_regular hlam hLam A c e R T hRT f hfn hs hz).2.1.comp ((c.mapCoordinates_smooth e).comp (by
        apply contDiff_pi.mpr
        intro i
        fin_cases i
        · exact contDiff_fst
        · exact (contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.fst
        · exact (contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.snd)).contDiffOn hm
      have heq : (h ∘ scalarPoint) ∘ (c.mapCoordinates e ∘ l) =
          (h ∘ c.map e) ∘ (KineticPoint.equivProd 1).symm := by
        funext q
        change h (scalarPoint (scalarCoordinates (c.map e (scalarPoint (l q))))) = _
        rw [scalarPoint_coordinates]
        apply congrArg (h ∘ c.map e)
        apply (KineticPoint.equivProd 1).injective
        rw [Equiv.apply_symm_apply]
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext i <;>
          have hi := Fin.eq_zero i <;> subst i <;> rfl
      apply nested_raw_isKineticC112On
        (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity))
      rwa [heq] at hs)
    (show reconstructionStrip c.activeInterval (ep.1.time - 1) U ⊆
      {p | p.velocity 0 ∈ c.active} from fun _ hp => hp.2.2)
  obtain ⟨C, -, hb⟩ :=
    (clockSourcePotential_regular hlam hLam A c e R T hRT f hfn hs hz).1
  obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
  have hD := mul_pos (abs_pos.mpr c.nonzero) (sq_pos_of_pos c.positive)
  let M := max C (3 * |c.vbar| / 2 / (|c.vbar| * c.r ^ 2) * max M 0)
  have hM : ∀ p, p.velocity 0 ∈ c.active → |((clockSourcePotential hlam hLam A c e T f ∘ sectionTwoPoint) ∘ c.map e) p| ≤ M ∧ |forwardScalarOperator A.a ((clockSourcePotential hlam hLam A c e T f ∘ sectionTwoPoint) ∘ c.map e) p| ≤ M := by
    intro p hp
    refine ⟨(hb _).trans (le_max_left _ _), ?_⟩
    rw [clockSourcePotential_physical_equation hlam hLam A c e R T hRT
      f hfn hs hz p hp, abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg (abs_nonneg _) hD.le)]
    apply le_trans _ (le_max_right _ _)
    apply mul_le_mul
    · exact div_le_div_of_nonneg_right (c.active_abs_bounds hp).2 hD.le
    · grind
    · exact abs_nonneg _
    · positivity
  have heU := WithTop.coe_lt_coe.mp ep.2.1
  have hi := strip_identity_C112 hlam hLam A c.activeInterval (ep.1.time - 1) U
    (by linarith) ep (by linarith) u hreg
    ((show ContinuousOn ((clockSourcePotential hlam hLam A c e T f ∘ sectionTwoPoint) ∘ c.map e) {p | p.velocity 0 ∈ Icc c.activeInterval.lo c.activeInterval.hi} from by
        apply (clockSourcePotential_boundary hlam hLam A c e R T hRT
          f hfn hs hz).1.comp ((continuous_sectionTwoPoint 1).comp (c.homeomorph e).continuous).continuousOn
        intro p hp
        apply (nested_intervalDomain_closure_iff clockNormalizedInterval _).mpr
        change -3 / 4 ≤ (p.velocity 0 - c.vbar) / c.r ∧
          (p.velocity 0 - c.vbar) / c.r ≤ 3 / 4
        constructor
        · apply (le_div_iff₀ c.positive).mpr
          have hh : c.vbar - 3 * c.r / 4 ≤ p.velocity 0 := hp.1
          linarith
        · apply (div_le_iff₀ c.positive).mpr
          have hh : p.velocity 0 ≤ c.vbar + 3 * c.r / 4 := hp.2
          linarith).mono (fun p hp => (nested_strip_union_exit_subset_closed c.activeInterval
      c.activeInterval subset_rfl (ep.1.time - 1) U hp).2))
    ⟨M, fun p hp => hM p hp.2.2⟩
  have hzero :
    (∫ p, clockSourcePotential hlam hLam A c e T f
    (sectionTwoPoint (c.map e p)) ∂stripExit hlam hLam A c.activeInterval U ep) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [(clock_forward_cone_finite hlam hLam A c U ep).1,
      ((strip_exit_probability hlam hLam A c.activeInterval
        (ep.1.time - 1) U ep (by linarith)).2.1)] with p hp hx
    rcases hx with hx | hx
    · have ht : R ≤ (c.map e p).time := by
        have hp' : p.time - e.time ≤ 2 * c.r ^ 2 * (c.map e p).time := by
          simpa [hep] using hp
        have hsqr := sq_pos_of_pos c.positive
        rw [hx.1] at hp'
        nlinarith
      exact (clockSourcePotential_regular hlam hLam A c e R T hRT
        f hfn hs hz).2.2.1 _ ht
    · exact clockSourcePotential_pullback_zero_faces hlam hLam A c e R T hRT
        f hfn hs hz p hx.2.2
  have hsource : (forwardScalarOperator A.a u) =ᵐ[
      stripGreen hlam hLam A c.activeInterval U ep]
      fun p => -(1 / (|c.vbar| * c.r ^ 2)) * clockWeightedProbe c e f p := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast c.activeInterval
      (stripEvolution hlam hLam A c.activeInterval).2 U ep] with p hp
    exact (clockSourcePotential_physical_equation hlam hLam A c e R T hRT
      f hfn hs hz p hp.2).trans (by dsimp [clockWeightedProbe]; ring)
  rw [integral_congr_ae hsource, integral_const_mul] at hi
  change u ep.1 = _ at hi
  change (∫ p, u p ∂stripExit hlam hLam A c.activeInterval U ep) = 0 at hzero
  rw [hzero] at hi
  rw [congrArg u hep] at hi
  grind

end

/-! # Actual clock Duhamel values equal the normalized infinite Green test integral -/

/-- The physical normalized initial pole has time and transported coordinate zero. -/
def clockPhysicalPole (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    StripPole clockNormalizedInterval ⊤ :=
  ⟨⟨0, fun _ => 0, fun _ => (e.velocity 0 - c.vbar) / c.r⟩,
    WithTop.coe_lt_top _, (c.mem_active_iff (e.velocity 0)).mp he⟩

/-- The literal position clock sends its source pole to the normalized initial pole. -/
theorem clock_map_pole c e he :
    c.map e e = (clockPhysicalPole c e he).1 := by
  ext i <;> simp [Clock.map, clockPhysicalPole]

/-- The actual physical normalized Green is exactly the established strip map of the same kernel. -/
theorem clockGreen_eq_stripGreenOfKernel
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c e he :
    clockGreen hlam hLam A c e he =
      stripGreenOfKernel clockNormalizedInterval (clockEvolution hlam hLam A c e).2
        ⊤ (clockPhysicalPole c e he) := rfl

/-! # The weighted clock identity for the actual infinite physical Green measure -/

/-- The advancing-clock cone holds on the actual infinite physical Green measure. -/
theorem clock_forward_cone_infinite
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) (c : Clock) e :
    ∀ᵐ p ∂stripGreen hlam hLam A c.activeInterval ⊤ e,
      p.time - e.1.time ≤ 2 * c.r ^ 2 * (c.map e.1 p).time := by
  apply stripGreen_infinite_ae_of_finite hlam hLam A c.activeInterval e
  intro T ht
  exact (clock_forward_cone_finite hlam hLam A c T
    (stripPoleFinite c.activeInterval e T ht)).2

/-- Compact nonnegative normalized interior tests satisfy the genuine infinite weighted identity. -/
theorem clock_weighted_test_infinite
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c e (he : e.velocity 0 ∈ c.active)
    f (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆
      {p | 0 < p.time ∧ p.velocity 0 ∈ normalizedActive}) :
    (∫ p, clockWeightedProbe c e f p ∂stripGreen hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩) =
      (|c.vbar| * c.r ^ 2) * ∫ p, exitProbePhysical f p
        ∂clockGreen hlam hLam A c e he := by
  obtain ⟨b, hb⟩ := ((exitProbePhysical_continuous_compact f).2.image continuous_time).bddAbove
  let R := max b 0 + 1
  have hR : 0 < R := by positivity
  have htimes : ∀ p ∈ tsupport (exitProbePhysical f), p.time < R := by
    intro p hp
    have ht := hb (show p.time ∈ KineticPoint.time '' tsupport (exitProbePhysical f)
      from ⟨p, hp, rfl⟩)
    have := le_max_left b 0
    linarith
  have hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0 := by
    intro p hp
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have ht := hb (show p.time ∈ KineticPoint.time '' tsupport (exitProbePhysical f)
      from ⟨p, hs, rfl⟩)
    have := le_max_left b 0
    linarith
  let ei : StripPole c.activeInterval ⊤ := ⟨e, WithTop.coe_lt_top _, he⟩
  let U := e.time + 2 * c.r ^ 2 * R + 1
  have hU : e.time < U := by
    have hpositive : 0 < 2 * c.r ^ 2 * R :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos c.positive)) hR
    linarith
  have hf := clock_weighted_test_finite hlam hLam A c e R (R + 1) U
    (by linarith) (by linarith) (stripPoleFinite c.activeInterval ei U hU) rfl f hfn (by
      intro p hp
      exact ⟨by linarith [htimes p hp], (hs hp).2⟩) hz
  have hv := by
    let T := R + 1
    have hT : 0 < T := by linarith
    have hRT : R < T := by linarith
    let ep := stripPoleFinite clockNormalizedInterval (clockPhysicalPole c e he) T hT
    have hleft : clockSourcePotential hlam hLam A c e T f
        (sectionTwoPoint (c.map e e)) = nestedSourcePotential clockNormalizedInterval
          (clockEvolution hlam hLam A c e) T f ep.1 := by
      rw [clock_map_pole c e he]
      rfl
    have hm := (congrArg (·.restrict {p | p.time < T})
      (congrArg (stripGreenOfKernel clockNormalizedInterval
        (clockEvolution hlam hLam A c e).2 ⊤) (Subtype.ext rfl))).trans
      (congrArg (·.restrict {p | p.time < T})
        (clockGreen_eq_stripGreenOfKernel hlam hLam A c e he).symm)
    exact hleft.trans ((nestedSourcePotential_eq_green A clockNormalizedInterval
      (clockEvolution hlam hLam A c e) T f ep).trans ((congrArg (∫ p, exitProbePhysical f p ∂·)
        ((stripGreenOfKernel_horizonRestriction clockNormalizedInterval
          (clockEvolution hlam hLam A c e).2 T ep).trans hm)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
        hz p (hRT.le.trans (not_lt.mp hp))))))
  have hstab : (∫ p, clockWeightedProbe c e f p
      ∂(stripGreen hlam hLam A c.activeInterval ⊤ ei).restrict {p | p.time < U}) =
      ∫ p, clockWeightedProbe c e f p ∂stripGreen hlam hLam A c.activeInterval ⊤ ei := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [clock_forward_cone_infinite hlam hLam A c ei] with p hp hlate
    have hclock : R ≤ (c.map e p).time := by nlinarith
    change |p.velocity 0| * exitProbePhysical f (c.map e p) = 0
    rw [hz _ hclock, mul_zero]
  exact hstab.symm.trans ((congrArg (∫ p, clockWeightedProbe c e f p ∂·)
      (stripGreen_finite_restrict_infinite hlam hLam A c.activeInterval ei U hU).symm).trans
      (hf.trans (congrArg (|c.vbar| * c.r ^ 2 * ·) hv)))

/-! # Finite masses of the actual measures in the clock pushforward identity -/

/-- The actual normalized infinite Green measure has finite mass, by the interval density
  estimate. -/
instance clockNativeGreen_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    IsFiniteMeasure (clockNativeGreen hlam hLam A c e he) := by
  obtain ⟨C, -, hc⟩ := Interval.interval_green_finite_mass
    (3 * lam / 5) (3 * Lam) (9 / 25) 9 (3 / 2) (by positivity) (by norm_num)
  have hh := @hc (-3 / 4) (3 / 4) (by norm_num)
    (c.extendedCoefficient lam A.a e) c.extendedVectorDrift
    (c.extended_sourceSetting hlam hLam A e)
    (intervalDomain_measurable clockNormalizedInterval)
    (clockEvolution hlam hLam A c e).1
    (clockEvolution hlam hLam A c e).2
    (clockEvolution_spec hlam hLam A c e) (by norm_num) 0
    (Measure.dirac (clockInitialState c e he)) isFiniteMeasure_dirac
    (clockNativeGreen hlam hLam A c e he)
    (clockNativeGreen_spec hlam hLam A c e he)
  exact ⟨hh.2⟩

/-- Finite mass survives the established physical coordinate map. -/
instance clockGreen_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    IsFiniteMeasure (clockGreen hlam hLam A c e he) := by
  unfold clockGreen
  infer_instance

/-- The physical velocity weight is Borel. -/
theorem clock_velocity_weight_measurable :
    Measurable (fun p : Point => ENNReal.ofReal |p.velocity 0|) :=
  (((continuous_apply 0).comp continuous_velocity).abs.measurable).ennreal_ofReal

/-- The actual physical infinite Green has finite mass after weighting by velocity. -/
instance clockWeightedGreen_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    IsFiniteMeasure ((stripGreen hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity (fun p => ENNReal.ofReal |p.velocity 0|)) := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  apply lt_of_le_of_lt
    (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (3 * |c.vbar| / 2)) ?_) ?_
  · filter_upwards [stripGreen_infinite_ae_future_carrier hlam hLam A c.activeInterval
      ⟨e, WithTop.coe_lt_top _, he⟩] with p hp
    exact ENNReal.ofReal_le_ofReal (c.active_abs_bounds hp.2).2
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-! # Genuine support properties of both measures in the weighted clock identity -/

/-- The normalized physical support is the open positive-time active strip. -/
def clockGreenSupport : Set Point := {p | 0 < p.time ∧ p.velocity 0 ∈ normalizedActive}

/-- The support used for determining the clock Green measure is open. -/
theorem isOpen_clockGreenSupport : IsOpen clockGreenSupport :=
  (isOpen_lt continuous_const continuous_time).inter
    (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity))

/-! # The exact weighted pushforward identity for the actual killed Green measures -/

/-- The literal position clock pushes velocity-weighted physical Green to the actual normalized
Green with factor exactly `|vbar| r²`. No density or analytic bridge is a premise. -/
theorem clock_green_pushforward
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c e (he : e.velocity 0 ∈ c.active) :
    Measure.map (c.map e) ((stripGreen hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity (fun p => ENNReal.ofReal |p.velocity 0|)) =
      ENNReal.ofReal (|c.vbar| * c.r ^ 2) • clockGreen hlam hLam A c e he := by
  have : IsFiniteMeasure ((stripGreen hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity
      (ENNReal.ofReal |·.velocity 0|)) :=
    clockWeightedGreen_isFiniteMeasure hlam hLam A c e he
  have := Measure.isFiniteMeasure_map
    ((stripGreen hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity
      (ENNReal.ofReal |·.velocity 0|)) (c.map e)
  have := Measure.smul_finite (clockGreen hlam hLam A c e he)
    (ENNReal.ofReal_ne_top : ENNReal.ofReal (|c.vbar| * c.r ^ 2) ≠ ⊤)
  apply nested_physical_measure_eq clockGreenSupport isOpen_clockGreenSupport
    (by
      apply (c.homeomorph e).measurableEmbedding.ae_map_iff.mpr
      apply (ae_withDensity_iff clock_velocity_weight_measurable).mpr
      filter_upwards [stripGreen_infinite_ae_future_carrier hlam hLam A c.activeInterval
        ⟨e, WithTop.coe_lt_top _, he⟩,
        clock_forward_cone_infinite hlam hLam A c
          ⟨e, WithTop.coe_lt_top _, he⟩] with p hp hc _
      refine ⟨?_, (c.mem_active_iff (p.velocity 0)).mp hp.2⟩
      change 0 < (c.map e p).time
      nlinarith)
    (Measure.ae_smul_measure (by
        rw [ae_iff]
        have hz := (reconstruction_green_infinite_zero_of_finite clockNormalizedInterval
          (clockEvolution hlam hLam A c e) (clockPhysicalPole c e he)
          clockGreenSupportᶜ isOpen_clockGreenSupport.measurableSet.compl) (fun T ht => by
          apply (ae_iff (p := fun p => p ∈ clockGreenSupport)).mp
          filter_upwards [reconstruction_green_ae_time_gt clockNormalizedInterval
            (clockEvolution hlam hLam A c e).2 T
            ⟨(clockPhysicalPole c e he).1, WithTop.coe_lt_coe.mpr ht,
              (clockPhysicalPole c e he).2.2⟩,
            stripGreenOfKernel_ae_mem_stripPast clockNormalizedInterval
              (clockEvolution hlam hLam A c e).2 T
              ⟨(clockPhysicalPole c e he).1, WithTop.coe_lt_coe.mpr ht,
                (clockPhysicalPole c e he).2.2⟩] with p hp hq
          exact ⟨hp, hq.2⟩)
        congr 1) _)
  intro f hs hn
  have hmap := integral_map
    (μ := (stripGreen hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity
      (fun p => ENNReal.ofReal |p.velocity 0|)) (c.continuous_map e).measurable.aemeasurable
    (exitProbePhysical_continuous_compact f).1.measurable.aestronglyMeasurable
  have hweight := integral_withDensity_eq_integral_toReal_smul
    (μ := stripGreen hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩)
    clock_velocity_weight_measurable
    (Filter.Eventually.of_forall (fun p : Point => ENNReal.ofReal_lt_top))
    (fun p => exitProbePhysical f (c.map e p))
  have hweight' := by
    simpa [clockWeightedProbe]
      using hweight
  exact hmap.trans (hweight'.trans ((clock_weighted_test_infinite hlam hLam A c e he
    f hn hs).trans (by rw [integral_smul_measure, ENNReal.toReal_ofReal
      (mul_pos (abs_pos.mpr c.nonzero) (sq_pos_of_pos c.positive)).le]; rfl)))

/-! # Exact Lebesgue normalization between Green carrier and physical clock coordinates -/

/-- Native product coordinates become physical coordinates by exchanging the spatial fields. -/
def poleDensityPhysicalHomeomorph : (ℝ × PDE.Vec 1 × PDE.Vec 1) ≃ₜ Point :=
  ((Homeomorph.refl ℝ).prodCongr (Homeomorph.prodComm (PDE.Vec 1) (PDE.Vec 1))).trans
    (KineticPoint.homeomorphProd 1).symm

/-- The native-to-physical product coordinate map preserves the literal kinetic volume. -/
theorem poleDensityPhysical_volumePreserving :
    MeasurePreserving poleDensityPhysicalHomeomorph volume volume := by
  have hp : MeasurePreserving (KineticPoint.equivProd 1).symm volume volume :=
    ⟨KineticPoint.measurable_equivProd_symm 1, rfl⟩
  exact hp.comp ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap)

/-- The established Green elapsed-to-physical map is a measurable embedding at clock time zero. -/
theorem poleDensityElapsed_measurableEmbedding :
    MeasurableEmbedding (elapsedPhysicalPoint 0 (R := ⊤)) := by
  have heq : (poleDensityPhysicalHomeomorph ∘
      Prod.map (Subtype.val : ElapsedTime ⊤ → ℝ) id) = elapsedPhysicalPoint 0 := by
    funext q
    apply (KineticPoint.equivProd 1).injective
    change (q.1.1, q.2.2, q.2.1) = (0 + q.1.1, q.2.2, q.2.1)
    simp
  exact heq ▸ (poleDensityPhysicalHomeomorph.measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime ⊤)).prodMap
      MeasurableEmbedding.id))

/-- Positive physical time is the exact range of the normalized Green carrier embedding. -/
theorem poleDensityElapsed_range :
    range (elapsedPhysicalPoint 0 (R := ⊤)) = {p : Point | 0 < p.time} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    change 0 < 0 + q.1.1
    simpa using q.1.2.1
  · intro hp
    refine ⟨(⟨p.time, hp, ENNReal.ofReal_lt_top⟩, p.velocity, p.position), ?_⟩
    ext i <;> simp [elapsedPhysicalPoint]

/-- The Green Lebesgue reference maps to the literal positive-time physical Lebesgue restriction. -/
theorem poleDensityElapsed_map_volume :
    (greenLebesgue 1).map (elapsedPhysicalPoint 0) =
      volume.restrict {p | 0 < p.time} := by
  have heq : elapsedPhysicalPoint 0 (R := ⊤) = poleDensityPhysicalHomeomorph ∘
      Prod.map Subtype.val id := by
    funext q
    apply (KineticPoint.equivProd 1).injective
    change (0 + q.1.1, q.2.2, q.2.1) = (q.1.1, q.2.2, q.2.1)
    simp
  have ht : (elapsedVolume ⊤).map Subtype.val =
      (volume : Measure ℝ).restrict (Ioi 0) := by
    refine (map_comap_subtype_coe (measurableSet_elapsedTime ⊤) volume).trans (congrArg volume.restrict ?_)
    ext t
    simp

  rw [heq, greenLebesgue, ← Measure.map_map poleDensityPhysicalHomeomorph.continuous.measurable
    (measurable_subtype_coe.prodMap measurable_id), ← Measure.map_prod_map _ _
      measurable_subtype_coe measurable_id, ht, Measure.map_id,
    Measure.restrict_prod_eq_prod_univ]
  refine (congrArg (fun s =>
    (volume.restrict s).map poleDensityPhysicalHomeomorph) ?_).symm.trans
      ((poleDensityPhysicalHomeomorph.measurableEmbedding.restrict_map
        volume {p | 0 < p.time}).symm.trans (congrArg (·.restrict {p | 0 < p.time})
        poleDensityPhysical_volumePreserving.map_eq))
  ext q
  change 0 < q.1 ↔ _
  simp

/-! # Extend the actual normalized Green density by zero with its exact norm -/

/-- Extend a native Green density to the actual physical clock space by zero at nonpositive
  times. -/
def poleDensityExtend (G : GreenCarrier 1 → ℝ≥0∞) : Point → ℝ≥0∞ :=
  Function.extend (elapsedPhysicalPoint 0) G (fun _ => 0)

/-- Zero extension through the actual elapsed embedding is Borel. -/
theorem poleDensityExtend_measurable {G} (hG : Measurable G) :
    Measurable (poleDensityExtend G) :=
  poleDensityElapsed_measurableEmbedding.measurable_extend hG measurable_const

/-- The extension equals the native density at every genuine elapsed point. -/
theorem poleDensityExtend_apply G (q : GreenCarrier 1) :
    poleDensityExtend G (elapsedPhysicalPoint 0 q) = G q :=
  poleDensityElapsed_measurableEmbedding.injective.extend_apply _ _ _

/-- The physical zero extension has support only at strictly positive physical clock times. -/
theorem poleDensityExtend_support G :
    Function.support (poleDensityExtend G) ⊆ {p : Point | 0 < p.time} := by
  intro p hp
  by_contra ht
  apply hp
  exact Function.extend_apply' _ _ _ (fun h => ht (poleDensityElapsed_range ▸ h))

/-- Exact zero extension preserves the full ambient physical Lebesgue norm. -/
theorem poleDensityExtend_eLpNorm {G} (hG : Measurable G)
    q :
    eLpNorm (poleDensityExtend G) q volume =
      eLpNorm G q (greenLebesgue 1) := by
  exact (eLpNorm_restrict_eq_of_support_subset (μ := (volume : Measure Point)) (p := q)
    (poleDensityExtend_measurable hG).aestronglyMeasurable (poleDensityExtend_support G)).symm.trans ((congrArg (eLpNorm (poleDensityExtend G) q ·) poleDensityElapsed_map_volume).symm.trans
      ((poleDensityElapsed_measurableEmbedding.eLpNorm_map_measure
        (μ := greenLebesgue 1) (g := poleDensityExtend G) (p := q)).trans (congrArg (eLpNorm · q (greenLebesgue 1)) (funext (poleDensityExtend_apply G)))))

/-- Mapping a native density through the actual elapsed embedding yields its physical extension. -/
theorem poleDensityExtend_map_withDensity {G} (hG : Measurable G) :
    ((greenLebesgue 1).withDensity G).map (elapsedPhysicalPoint 0) =
      volume.withDensity (poleDensityExtend G) := by
  have hmap : ((greenLebesgue 1).withDensity G).map (elapsedPhysicalPoint 0) =
      ((greenLebesgue 1).map (elapsedPhysicalPoint 0)).withDensity (poleDensityExtend G) := by
    apply Measure.ext
    intro S hS
    rw [poleDensityElapsed_measurableEmbedding.map_apply,
      withDensity_apply _ (poleDensityElapsed_measurableEmbedding.measurable hS),
      withDensity_apply _ hS,
      setLIntegral_map hS (poleDensityExtend_measurable hG)
        poleDensityElapsed_measurableEmbedding.measurable]
    apply lintegral_congr
    intro q
    exact (poleDensityExtend_apply G q).symm
  refine hmap.trans ((congrArg (·.withDensity (poleDensityExtend G))
    poleDensityElapsed_map_volume).trans ?_)
  apply Measure.ext
  intro S hS
  rw [withDensity_apply _ hS, withDensity_apply _ hS,
    Measure.restrict_restrict hS]
  rw [← lintegral_indicator hS, ← lintegral_indicator
    (hS.inter (isOpen_lt continuous_const continuous_time).measurableSet)]
  refine congrArg (fun f : Point → ℝ≥0∞ => ∫⁻ p, f p ∂volume) ?_
  funext p
  by_cases hp : p ∈ S
  · by_cases ht : 0 < p.time
    · rw [Set.indicator_of_mem (show p ∈ S ∩ {p : Point | 0 < p.time}
        from ⟨hp, ht⟩), Set.indicator_of_mem hp]
    · have hz : poleDensityExtend G p = 0 := by
        by_contra hn
        exact ht (poleDensityExtend_support G hn)
      simp [hp, ht, hz]
  · simp [hp]

/-! # The actual normalized physical Green has a uniform real Lebesgue density -/

/-! # Exact pullback of physical normalized densities through the actual clock -/

/-! # Remove the actual velocity weight and obtain the physical pole density -/

/-- The inverse velocity weight is masked to the actual physical active interval. -/
def poleInverseVelocity (c : Clock) (p : Point) : ℝ :=
  by
    classical
    exact if p.velocity 0 ∈ c.active then 1 / |p.velocity 0| else 0

/-- The masked inverse velocity weight is Borel. -/
theorem poleInverseVelocity_measurable c : Measurable (poleInverseVelocity c) := by
  classical
  exact Measurable.ite (isOpen_Ioo.preimage ((continuous_apply 0).comp
    continuous_velocity)).measurableSet
    (measurable_const.div ((continuous_apply 0).comp continuous_velocity).abs.measurable)
    measurable_const

/-- The active strip bounds the inverse velocity uniformly by twice the inverse centre speed. -/
theorem poleInverseVelocity_le c p :
    poleInverseVelocity c p ≤ 2 / |c.vbar| := by
  have hc := abs_pos.mpr c.nonzero
  unfold poleInverseVelocity
  split
  next hp =>
    have hb := (c.active_abs_bounds hp).1
    apply (div_le_div_iff₀ (lt_of_lt_of_le (by linarith) hb) hc).mpr
    nlinarith
  next => positivity

/-- The literal physical pole density obtained by removing the velocity weight. -/
def polePhysicalDensity (c : Clock) (e : Point) (F : Point → ℝ) (p : Point) : ℝ :=
  ((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹ * F (c.map e p)) * poleInverseVelocity c p

/-- The physical density formula is Borel. -/
theorem polePhysicalDensity_measurable c e F
    (hF : Measurable F) : Measurable (polePhysicalDensity c e F) :=
  (measurable_const.mul (hF.comp (c.continuous_map e).measurable)).mul
    (poleInverseVelocity_measurable c)

/-- The physical density formula is nonnegative when the normalized density is nonnegative. -/
theorem polePhysicalDensity_nonneg c e F
    (hF : ∀ p, 0 ≤ F p) p : 0 ≤ polePhysicalDensity c e F p :=
      mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (inv_nonneg.mpr (pow_nonneg c.positive.le _)))
        (hF _)) (by
            unfold poleInverseVelocity
            split
            · positivity
            · exact le_rfl)

/-- The actual physical Green has exactly the density computed from the actual normalized one. -/
theorem clock_physical_green_density
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c e he
    F (hF : Measurable F) (hFn : ∀ p, 0 ≤ F p)
    (hFd : clockGreen hlam hLam A c e he =
      volume.withDensity (fun p => ENNReal.ofReal (F p))) :
    stripGreen hlam hLam A c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩ =
      volume.withDensity (fun p => ENNReal.ofReal (polePhysicalDensity c e F p)) := by
  let μ := stripGreen hlam hLam A c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩
  have hi : (μ.withDensity (fun p => ENNReal.ofReal |p.velocity 0|)).withDensity
      (fun p => ENNReal.ofReal (poleInverseVelocity c p)) = μ := by
    rw [← withDensity_mul μ clock_velocity_weight_measurable
      (poleInverseVelocity_measurable c).ennreal_ofReal]
    have hh : ((fun p => ENNReal.ofReal |p.velocity 0|) *
        fun p => ENNReal.ofReal (poleInverseVelocity c p)) =ᵐ[μ] 1 := by
      filter_upwards [stripGreen_infinite_ae_future_carrier hlam hLam A c.activeInterval
        ⟨e, WithTop.coe_lt_top _, he⟩] with p hp
      have hc := abs_pos.mpr c.nonzero
      have hpactive : p.velocity 0 ∈ c.active := hp.2
      change ENNReal.ofReal |p.velocity 0| * ENNReal.ofReal (poleInverseVelocity c p) = 1
      rw [poleInverseVelocity, ite_eq_left hpactive, ← ENNReal.ofReal_mul (abs_nonneg _),
        mul_one_div_cancel (lt_of_lt_of_le (by linarith) (c.active_abs_bounds hp.2).1).ne', ENNReal.ofReal_one]
    exact (withDensity_congr_ae hh).trans withDensity_one
  have hm : Measurable (fun p => ENNReal.ofReal
      ((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹ * F (c.map e p))) := (measurable_const.mul (hF.comp
        (c.continuous_map e).measurable)).ennreal_ofReal
  have clock_weightedGreen_density :
    (stripGreen hlam hLam A c.activeInterval ⊤
    ⟨e, WithTop.coe_lt_top _, he⟩).withDensity (fun p => ENNReal.ofReal |p.velocity 0|) =
    volume.withDensity (fun p => ENNReal.ofReal
      ((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹ * F (c.map e p))) := by
    have hD : 0 ≤ |c.vbar| * c.r ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
    refine (show (stripGreen hlam hLam A c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩).withDensity (fun p => ENNReal.ofReal |p.velocity 0|) = ENNReal.ofReal (|c.vbar| * c.r ^ 2) • (clockGreen hlam hLam A c e he).map (c.inverse e) from by
        have h := congrArg (fun μ : Measure Point => μ.map (c.inverse e))
          (clock_green_pushforward hlam hLam A c e he)
        have hi (μ : Measure Point) : (μ.map (c.map e)).map (c.inverse e) = μ := by
          rw [Measure.map_map (c.continuous_inverse e).measurable (c.continuous_map e).measurable]
          have heq : c.inverse e ∘ c.map e = id := funext (c.inverse_map e)
          rw [heq, Measure.map_id]
        exact (hi _).symm.trans (h.trans (Measure.map_smul _ (c.continuous_inverse
          e).measurable.aemeasurable))).trans ((congrArg (fun μ : Measure Point =>
      ENNReal.ofReal (|c.vbar| * c.r ^ 2) • μ.map (c.inverse e)) hFd).trans ?_)
    rw [(show (volume.withDensity (fun p => ENNReal.ofReal (F p))).map (c.inverse e) = (volume.map (c.inverse e)).withDensity (fun p => ENNReal.ofReal (F (c.map e p))) from by
        apply Measure.ext
        intro S hS
        rw [Measure.map_apply (c.continuous_inverse e).measurable hS,
          withDensity_apply _ ((c.continuous_inverse e).measurable hS), withDensity_apply _ hS]
        refine (lintegral_congr (fun p => ?_)).trans (setLIntegral_map (μ := (volume : Measure Point)) hS
          (hF.comp (c.continuous_map e).measurable).ennreal_ofReal
          (c.continuous_inverse e).measurable).symm
        exact congrArg (fun q : Point => ENNReal.ofReal (F q)) (c.map_inverse e p).symm), (c.map_inverse_volume e), withDensity_smul_measure, smul_smul]
    have hx := withDensity_smul' (μ := (volume : Measure Point))
      (ENNReal.ofReal (|c.vbar| * c.r ^ 2) * ENNReal.ofReal ((c.r ^ 6)⁻¹))
      (fun p => ENNReal.ofReal (F (c.map e p)))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    refine hx.symm.trans ?_
    apply congrArg volume.withDensity
    funext p
    exact ((ENNReal.ofReal_mul (mul_nonneg hD (inv_nonneg.mpr (pow_nonneg c.positive.le _)))).trans
      (congrArg (fun x : ℝ≥0∞ => x * ENNReal.ofReal (F (c.map e p)))
        (ENNReal.ofReal_mul hD))).symm
  refine hi.symm.trans ((congrArg (fun ν : Measure Point => ν.withDensity
    (fun p => ENNReal.ofReal (poleInverseVelocity c p)))
      (clock_weightedGreen_density)).trans
      ((withDensity_mul (volume : Measure Point) hm
        (poleInverseVelocity_measurable c).ennreal_ofReal).symm.trans (congrArg volume.withDensity ?_)))
  funext p
  exact (ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
    (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (inv_nonneg.mpr (pow_nonneg c.positive.le _)))
    (hFn _))).symm

/-! # The physical density norm has the literal kinetic scaling exponent -/

/-- The exact pole density formula has the source norm bound with exponent `6/q - 4`. -/
theorem polePhysicalDensity_eLpNorm_bound c e F
    (hF : Measurable F) (hFn : ∀ p, 0 ≤ F p) q C (hq : 0 < q) (_hC : 0 ≤ C)
    (hn : eLpNorm F (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C) :
    eLpNorm (polePhysicalDensity c e F) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (2 * C * c.r ^ (6 / q - 4)) := by
  have hb := eLpNorm_mono_ae (μ := (volume : Measure Point)) (p := ENNReal.ofReal q)
    (g := fun p => (2 / c.r ^ 4) * F (c.map e p))
    (polePhysicalDensity_measurable c e F hF).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => (show |polePhysicalDensity c e F p| ≤ |(2 / c.r ^ 4) * F (c.map e p)| from by
        rw [abs_of_nonneg (polePhysicalDensity_nonneg c e F hFn p),
          abs_of_nonneg (mul_nonneg (div_nonneg (by norm_num) (pow_nonneg c.positive.le _)) (hFn _))]
        refine (show polePhysicalDensity c e F p =
          (((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹) * poleInverseVelocity c p) * F (c.map e p)
            from by unfold polePhysicalDensity; ring).le.trans
          (mul_le_mul_of_nonneg_right ?_ (hFn _))
        apply (mul_le_mul_of_nonneg_left (poleInverseVelocity_le c p)
          (mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
            (inv_nonneg.mpr (pow_nonneg c.positive.le _)))).trans_eq
        field_simp [c.nonzero, ne_of_gt c.positive])))
  have hnorm : eLpNorm (fun p => (2 / c.r ^ 4) * F (c.map e p)) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (2 / c.r ^ 4) * ENNReal.ofReal (c.r ^ (6 / q : ℝ)) *
        eLpNorm F (ENNReal.ofReal q) volume := by
    have hs := eLpNorm_const_smul (2 / c.r ^ 4) (F ∘ c.map e) (ENNReal.ofReal q)
      (volume : Measure Point)
    exact hs.trans (by have poleDensity_clock_eLpNorm :
                         eLpNorm (F ∘ c.map e) (ENNReal.ofReal q) volume =
                         ENNReal.ofReal (c.r ^ (6 / q)) * eLpNorm F (ENNReal.ofReal q) volume := by
                         have hm := eLpNorm_map_measure (μ := (volume : Measure Point))
                           (p := ENNReal.ofReal q) hF.aestronglyMeasurable (c.continuous_map e).measurable.aemeasurable
                         refine hm.symm.trans ((congrArg (eLpNorm F (ENNReal.ofReal q) ·) (by
                             have hr := pow_pos c.positive 6
                             have hs : ENNReal.ofReal (c.r ^ 6) • Measure.map (c.inverse e) volume =
                                 (volume : Measure Point) := by
                               rw [c.map_inverse_volume, smul_smul, ← ENNReal.ofReal_mul hr.le,
                                 mul_inv_cancel₀ (ne_of_gt hr), ENNReal.ofReal_one, one_smul]
                             have heq : c.map e ∘ c.inverse e = id := funext (c.map_inverse e)
                             calc
                               Measure.map (c.map e) volume =
                                   Measure.map (c.map e) (ENNReal.ofReal (c.r ^ 6) •
                                     Measure.map (c.inverse e) volume) := congrArg (Measure.map (c.map e)) hs.symm
                               _ = ENNReal.ofReal (c.r ^ 6) • volume := by
                                 rw [Measure.map_smul _ (c.continuous_map e).measurable.aemeasurable,
                                   Measure.map_map (c.continuous_map e).measurable
                                     (c.continuous_inverse e).measurable, heq, Measure.map_id])).trans ((eLpNorm_smul_measure_of_ne_zero_of_ne_top (μ := (volume : Measure Point))
                           (f := F) (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top (ENNReal.ofReal (c.r ^ 6))).trans ?_))
                         rw [smul_eq_mul]
                         congr 1
                         rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le,
                           ENNReal.ofReal_rpow_of_pos (pow_pos c.positive 6)]
                         apply congrArg ENNReal.ofReal
                         rw [← Real.rpow_natCast c.r 6, ← Real.rpow_mul c.positive.le]
                         rfl
                       rw [Real.enorm_of_nonneg (by positivity),
      poleDensity_clock_eLpNorm, mul_assoc])
  apply hb.trans (hnorm.le.trans ((mul_le_mul_of_nonneg_left hn zero_le).trans_eq ?_))
  have hk : 0 ≤ 2 / c.r ^ 4 := div_nonneg (by norm_num) (pow_nonneg c.positive.le _)
  rw [← ENNReal.ofReal_mul hk,
    ← ENNReal.ofReal_mul (mul_nonneg hk (Real.rpow_nonneg c.positive.le _))]
  apply congrArg ENNReal.ofReal
  rw [Real.rpow_sub c.positive]
  rw [show c.r ^ (4 : ℝ) = c.r ^ (4 : ℕ) from Real.rpow_natCast c.r 4]
  field_simp [ne_of_gt c.positive]

/-! # Uniform one-sign pole density of the actual physical infinite Green measure -/

/-- The actual one-sign infinite physical Green measure has a nonnegative Lebesgue density
with the exact `r^(6/q-4)` norm bound. The constant is uniform in coefficient derivatives,
clock centres, radii and starting points. The analytic classical inputs remain explicit. -/
theorem one_sign_pole_density
    {lam Lam} hlam hLam
    q (hq : 1 < q) (hq2 : q < 3 / 2) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock) e
      (he : e.velocity 0 ∈ c.active), ∃ g,
      Measurable g ∧ (∀ p, 0 ≤ g p) ∧
      stripGreen hlam hLam A c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩ =
        volume.withDensity (fun p => ENNReal.ofReal (g p)) ∧
      eLpNorm g (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (C * c.r ^ (6 / q - 4)) ∧
      (∀ᵐ p ∂stripGreen hlam hLam A c.activeInterval ⊤
        ⟨e, WithTop.coe_lt_top _, he⟩, e.time < p.time ∧ p.velocity 0 ∈ c.active) := by
  obtain ⟨C, hC, hc⟩ := Interval.interval_green_density
    (3 * lam / 5) (3 * Lam) (9 / 25) 9 (3 / 2)
    (by positivity) (by linarith) (by norm_num) (by norm_num) (by norm_num) q hq hq2
  have hc : ∀ A c e he, ∃ G, Measurable G ∧ clockNativeGreen hlam hLam A c e he = (greenLebesgue 1).withDensity G ∧ eLpNorm G (ENNReal.ofReal q) (greenLebesgue 1) ≤ ENNReal.ofReal C ∧ clockNativeGreen hlam hLam A c e he univ < ⊤ := by
    intro A c e he
    obtain ⟨G, hm, hd, hn, hf⟩ := @hc (-3 / 4) (3 / 4) (by norm_num)
      (c.extendedCoefficient lam A.a e) c.extendedVectorDrift
      (c.extended_sourceSetting hlam hLam A e)
      (intervalDomain_measurable clockNormalizedInterval)
      (clockEvolution hlam hLam A c e).1
      (clockEvolution hlam hLam A c e).2
      (clockEvolution_spec hlam hLam A c e) (by norm_num) 0
      (Measure.dirac (clockInitialState c e he)) isFiniteMeasure_dirac
      (clockNativeGreen hlam hLam A c e he)
      (clockNativeGreen_spec hlam hLam A c e he)
    exact ⟨G, hm, hd, hn.trans (le_of_eq ((congrArg (ENNReal.ofReal C * ·)
      (Measure.dirac_apply_of_mem (mem_univ _))).trans
      (mul_one _))), hf⟩
  have hc : ∀ A c e he, ∃ F, Measurable F ∧ (∀ p, 0 ≤ F p) ∧ clockGreen hlam hLam A c e he = volume.withDensity (fun p => ENNReal.ofReal (F p)) ∧ eLpNorm F (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C := by
    intro A c e he
    obtain ⟨G, hm, hd, hn, -⟩ := hc A c e he
    obtain ⟨F, hFm, hFn, hFd, hFN, hFLp⟩ := real_density_of_eLpNorm_bound volume
      (clockGreen hlam hLam A c e he) (poleDensityExtend G)
      (poleDensityExtend_measurable hm)
        ((congrArg (·.map (elapsedPhysicalPoint 0)) hd).trans
          (poleDensityExtend_map_withDensity hm)) q C (by linarith) hC.le
        ((poleDensityExtend_eLpNorm hm _).le.trans hn)
    refine ⟨F, hFm, hFn, hFd, ?_⟩
    exact (ENNReal.ofReal_toReal hFLp.eLpNorm_ne_top).symm.le.trans
      (ENNReal.ofReal_le_ofReal hFN)
  refine ⟨2 * C, by positivity, ?_⟩
  intro A c e he
  obtain ⟨F, hFm, hFn, hFd, hFN⟩ := hc A c e he
  exact ⟨polePhysicalDensity c e F, polePhysicalDensity_measurable c e F hFm,
    polePhysicalDensity_nonneg c e F hFn,
    clock_physical_green_density hlam hLam A c e he F hFm hFn hFd,
    polePhysicalDensity_eLpNorm_bound c e F hFm hFn q C (by linarith) hC.le hFN,
    stripGreen_infinite_ae_future_carrier hlam hLam A c.activeInterval
      ⟨e, WithTop.coe_lt_top _, he⟩⟩

/-! # The unproved source clock-pushforward proposition

This states companion paper, Proposition 8.3, including concentration,
weighted measure identification, and the uniform physical density estimate.
It is taken as an explicit hypothesis where used.
-/

/-- The physical initial pole in the all-time active strip. -/
def densityClockPole (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    StripPole c.activeInterval ⊤ := ⟨e, WithTop.coe_lt_top _, he⟩

/-- The physical all-time strip on which the clock density is estimated. -/
def densityClockStrip (c : Clock) (e : Point) : Set Point :=
  {z | e.time < z.time ∧ z.velocity 0 ∈ c.active}

/-- The complete source clock-pushforward proposition, currently a conditional premise. -/
def PushforwardStatement : Prop :=
  ∀ (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
    (∀ (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
      (he : e.velocity 0 ∈ c.active),
      let Γ := stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c e he)
      Γ {z | ¬0 < Real.sign c.vbar * (z.position 0 - e.position 0)} = 0 ∧
        (Γ.withDensity (fun z => ENNReal.ofReal |z.velocity 0|)).map (c.map e) =
          ENNReal.ofReal (|c.vbar| * c.r ^ 2) • clockGreen hlam hLam A c e he) ∧
    (∀ (q : ℝ), (1 < q ∧ q < 3 / 2) →
      ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
        (he : e.velocity 0 ∈ c.active),
        ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
          stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c e he) =
            (volume.restrict (densityClockStrip c e)).withDensity
              (fun z => ENNReal.ofReal (G z)) ∧
          MemLp G (ENNReal.ofReal q) (volume.restrict (densityClockStrip c e)) ∧
          (eLpNorm G (ENNReal.ofReal q)
            (volume.restrict (densityClockStrip c e))).toReal ≤ C * c.r ^ (6 / q - 4))

/-! # The clock proposition from the interval density estimate -/

/-- The clock proposition follows from the interval density estimate, with the Dirichlet
solvability hypothesis kept explicit rather than hidden in the proposition. -/
theorem pushforwardStatement_holds :
    PushforwardStatement := by
  intro lam Lam hlam hLam
  constructor
  · intro A c e he
    exact ⟨by
        apply (ae_iff).mp
        filter_upwards [stripGreen_infinite_ae_future_carrier hlam hLam A c.activeInterval
          (densityClockPole c e he),
          clock_forward_cone_infinite hlam hLam A c (densityClockPole c e he)] with p hp hc
        have hs : 0 < (c.map e p).time := by
          change _ ≤ 2 * c.r ^ 2 * (c.map e p).time at hc
          nlinarith [sq_pos_of_pos c.positive]
        rcases lt_or_gt_of_ne c.nonzero with hv | hv
        · simp only [Real.sign_of_neg hv, neg_one_mul]
          exact neg_pos.mpr
            ((div_pos_iff.mp hs).resolve_left (by simp [(mul_neg_of_neg_of_pos hv (sq_pos_of_pos c.positive)).not_gt])).1
        · simpa [Real.sign_of_pos hv, one_mul] using
            ((div_pos_iff.mp hs).resolve_right (fun hn => (not_lt_of_ge
              (mul_pos hv (sq_pos_of_pos c.positive)).le) hn.2)).1,
      clock_green_pushforward hlam hLam A c e he⟩
  · intro q hq
    obtain ⟨C, hC, hc⟩ := one_sign_pole_density hlam hLam q hq.1 hq.2
    refine ⟨C, hC, ?_⟩
    intro A c e he
    obtain ⟨G, hGm, hGn, hGE, hGN, hGs⟩ := hc A c e he
    have hS : MeasurableSet (densityClockStrip c e) :=
      (isOpen_lt continuous_const continuous_time).measurableSet.inter
        (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity)).measurableSet
    have hbound := (eLpNorm_mono_measure G
      (Measure.restrict_le_self (μ := (volume : Measure Point))
        (s := densityClockStrip c e))).trans hGN
    refine ⟨G, hGm, hGn, ?_, hbound.trans_lt ENNReal.ofReal_lt_top, ?_⟩
    · calc
        _ = (stripGreen hlam hLam A c.activeInterval ⊤
            (densityClockPole c e he)).restrict (densityClockStrip c e) :=
          (Measure.restrict_eq_self_of_ae_mem hGs).symm
        _ = _ := (congrArg (·.restrict (densityClockStrip c e)) hGE).trans
            (restrict_withDensity hS _)
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg c.positive.le _)))

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
