module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRepresentation
public import HypoellipticAleksandrov.KineticAleksandrov.Interval.Green
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMass
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripIntervalBoundary
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRestart
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE
open Evolution HypoellipticAleksandrov MeasureTheory SectionTwo Set TheoremA

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock)

section
open Green
open scoped ENNReal NNReal
/-- The starting state for the normalized killed evolution has normalized transported coordinate
  zero. -/
def clockInitialState (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    EvolutionState (intervalDomain clockNormalizedInterval) (fun _ => 0) 0 :=
  ⟨((fun _ => (e.velocity 0 - c.vbar) / c.r), fun _ => 0), by
    refine ⟨?_, mem_univ _⟩
    rw [mem_movingDomain_iff, sub_zero, intervalDomain, mem_oneDimensionalAxisBox_iff]
    exact (c.mem_active_iff (e.velocity 0)).mp he⟩

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active)
include hH hLE hlam hLam A he

/-- The normalized Green carrier measure is obtained from the actual, uniquely realized
  evolution. -/
def clockNativeGreen :
    Measure (GreenCarrier 1) :=
  greenMeasure (clockEvolution hH hLE hlam hLam A c e).2 0 ⊤ (by simp)
    (Measure.dirac (clockInitialState c e he))

/-- The normalized physical Green measure uses the established elapsed-to-physical coordinate
  map. -/
def clockGreen :
    Measure Point :=
  (clockNativeGreen hH hLE hlam hLam A c e he).map (elapsedPhysicalPoint 0)

end

/-- The actual normalized carrier measure has the exact canonical Green characterization. -/
theorem clockNativeGreen_spec (e : Point) (he : e.velocity 0 ∈ c.active) :
    IsGreenMeasure (clockEvolution hH hLE hlam hLam A c e).2 0 ⊤
      (Measure.dirac (clockInitialState c e he))
      (clockNativeGreen hH hLE hlam hLam A c e he) :=
  greenMeasure_spec _ 0 ⊤ (by simp) _

/-- The landed interval theorem gives a uniform density for the actual normalized clock Green.
The constant depends only on ellipticity and the exponent, not on the clock or coefficient jets. -/
theorem clockNativeGreen_density
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (q : ℝ) (hq : 1 < q) (hq2 : q < (3 : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
      (he : e.velocity 0 ∈ c.active),
      ∃ G : GreenCarrier 1 → ℝ≥0∞, Measurable G ∧
        clockNativeGreen hH hLE hlam hLam A c e he = (greenLebesgue 1).withDensity G ∧
        eLpNorm G (ENNReal.ofReal q) (greenLebesgue 1) ≤ ENNReal.ofReal C ∧
        clockNativeGreen hH hLE hlam hLam A c e he univ < ⊤ := by
  obtain ⟨C, hC, hc⟩ := Interval.interval_green_density hH hLE
    (3 * lam / 5) (3 * Lam) (9 / 25) 9 (3 / 2)
    (by positivity) (by linarith) (by norm_num) (by norm_num) (by norm_num) q hq hq2
  refine ⟨C, hC, ?_⟩
  intro A c e he
  obtain ⟨G, hm, hd, hn, hf⟩ := @hc (-3 / 4) (3 / 4) (by norm_num)
    (c.extendedCoefficient lam A.a e) c.extendedVectorDrift
    (c.extended_sourceSetting hlam hLam A e)
    (intervalDomain_measurable clockNormalizedInterval)
    (clockEvolution hH hLE hlam hLam A c e).1
    (clockEvolution hH hLE hlam hLam A c e).2
    (clockEvolution_spec hH hLE hlam hLam A c e) (by norm_num) 0
    (Measure.dirac (clockInitialState c e he)) isFiniteMeasure_dirac
    (clockNativeGreen hH hLE hlam hLam A c e he)
    (clockNativeGreen_spec hH hLE hlam hLam A c e he)
  have hm1 : (Measure.dirac (clockInitialState c e he)) univ = 1 :=
    Measure.dirac_apply_of_mem (mem_univ _)
  exact ⟨G, hm, hd, hn.trans (le_of_eq ((congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal C * x) hm1).trans
    (mul_one _))), hf⟩
end

section
open Parabolic
/-- A weighted compact normalized probe expressed in physical coordinates. -/
def clockWeightedProbe (c : Clock) (e : Point) (f : exitProbeSubmodule) : Point → ℝ :=
  fun p => |p.velocity 0| * exitProbePhysical f (c.map e p)

section
variable (e : Point) (R T U : ℝ) (hRT : R < T) (hU : e.time + 2 * c.r ^ 2 * R ≤ U) (ep : StripPole c.activeInterval (U : WithTop ℝ)) (hep : ep.1 = e) (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p) (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier}) (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0)
include hRT hU hep hfn hs hz

/-- The genuine test has zero exit integral at every physical horizon past the clock cutoff. -/
theorem clock_test_exit_zero :
    (∫ p, clockSourcePotential hH hLE hlam hLam A c e T f
      (sectionTwoPoint (c.map e p)) ∂stripExit hH hLE hlam hLam A c.activeInterval U ep) = 0 := by
  have hc := (clock_forward_cone_finite hH hLE hlam hLam A c U ep).1
  have hex : ∀ᵐ p ∂stripExit hH hLE hlam hLam A c.activeInterval U ep,
      p ∈ reconstructionExit c.activeInterval (ep.1.time - 1) U := by
    rw [ae_iff]
    exact (strip_exit_probability hH hLE hlam hLam A c.activeInterval
      (ep.1.time - 1) U ep (by linarith)).2.1
  apply integral_eq_zero_of_ae
  filter_upwards [hc, hex] with p hp hx
  rcases hx with hx | hx
  · have ht : R ≤ (c.map e p).time := by
      have hp' : p.time - e.time ≤ 2 * c.r ^ 2 * (c.map e p).time := by
        simpa only [hep] using hp
      have hsqr := sq_pos_of_pos c.positive
      rw [hx.1] at hp'
      nlinarith
    exact (clockSourcePotential_regular hH hLE hlam hLam A c e R T hRT
      f hfn hs hz).2.2.1 _ ht
  · exact clockSourcePotential_pullback_zero_faces hH hLE hlam hLam A c e R T hRT
      f hfn hs hz p hx.2.2

/-- The literal full-test strip identity gives the weighted compact-probe integral.
All regularity, boundedness and the zero exit term are proved from the actual normalized solver. -/
theorem clock_weighted_test_finite :
    (∫ p, clockWeightedProbe c e f p ∂stripGreen hH hLE hlam hLam A c.activeInterval U ep) =
      (|c.vbar| * c.r ^ 2) * clockSourcePotential hH hLE hlam hLam A c e T f
        (sectionTwoPoint (c.map e e)) := by
  let u := (clockSourcePotential hH hLE hlam hLam A c e T f ∘ sectionTwoPoint) ∘ c.map e
  have hu := clock_pullback_C112 c e _
    (clockSourcePotential_regular hH hLE hlam hLam A c e R T hRT f hfn hs hz).2.1
  have hreg := clock_C112_mono hu
    (show reconstructionStrip c.activeInterval (ep.1.time - 1) U ⊆
      {p | p.velocity 0 ∈ c.active} from fun _ hp => hp.2.2)
  have hcont := clockSourcePotential_pullback_continuous hH hLE hlam hLam A c e R T hRT
    f hfn hs hz
  obtain ⟨M, hM⟩ := clockSourcePotential_pullback_bounded hH hLE hlam hLam A c e R T hRT
    f hfn hs hz
  have heU := WithTop.coe_lt_coe.mp ep.2.1
  have hi := strip_identity_C112 hH hLE hlam hLam A c.activeInterval (ep.1.time - 1) U
    (by linarith) ep (by linarith) u hreg
    (hcont.mono (fun p hp => (nested_strip_union_exit_subset_closed c.activeInterval
      c.activeInterval subset_rfl (ep.1.time - 1) U hp).2))
    ⟨M, fun p hp => hM p hp.2.2⟩
  have hzero := clock_test_exit_zero hH hLE hlam hLam A c e R T U hRT hU ep hep
    f hfn hs hz
  have hsource : (fun p => forwardScalarOperator A.a u p) =ᵐ[
      stripGreen hH hLE hlam hLam A c.activeInterval U ep]
      fun p => -(1 / (|c.vbar| * c.r ^ 2)) * clockWeightedProbe c e f p := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast c.activeInterval
      (stripEvolution hH hLE hlam hLam A c.activeInterval).2 U ep] with p hp
    exact (clockSourcePotential_physical_equation hH hLE hlam hLam A c e R T hRT
      f hfn hs hz p hp.2).trans (by dsimp [clockWeightedProbe]; ring)
  rw [integral_congr_ae hsource, integral_const_mul] at hi
  change u ep.1 = _ - _ at hi
  change (∫ p, u p ∂stripExit hH hLE hlam hLam A c.activeInterval U ep) = 0 at hzero
  rw [hzero] at hi
  have hv :=
    ne_of_gt (mul_pos (abs_pos.mpr c.nonzero) (sq_pos_of_pos c.positive))
  have heval := congrArg u hep
  rw [heval] at hi
  have hi' : clockSourcePotential hH hLE hlam hLam A c e T f
      (sectionTwoPoint (c.map e e)) =
      (∫ p, clockWeightedProbe c e f p ∂stripGreen hH hLE hlam hLam A
        c.activeInterval U ep) / (|c.vbar| * c.r ^ 2) := hi.trans (by ring)
  exact ((eq_div_iff hv).mp hi').symm.trans (mul_comm _ _)
end

end

section
variable (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active)
include he

/-- The physical normalized initial pole has time and transported coordinate zero. -/
def clockPhysicalPole :
    StripPole clockNormalizedInterval ⊤ :=
  ⟨⟨0, fun _ => 0, fun _ => (e.velocity 0 - c.vbar) / c.r⟩,
    WithTop.coe_lt_top _, (c.mem_active_iff (e.velocity 0)).mp he⟩

/-- The literal position clock sends its source pole to the normalized initial pole. -/
theorem clock_map_pole :
    c.map e e = (clockPhysicalPole c e he).1 := by
  ext i <;> simp [Clock.map, clockPhysicalPole]

end

section
variable (e : Point) (he : e.velocity 0 ∈ c.active)

/-- The actual physical normalized Green is exactly the established strip map of the same kernel. -/
theorem clockGreen_eq_stripGreenOfKernel :
    clockGreen hH hLE hlam hLam A c e he =
      stripGreenOfKernel clockNormalizedInterval (clockEvolution hH hLE hlam hLam A c e).2
        ⊤ (clockPhysicalPole c e he) := rfl

/-- Late vanishing identifies the genuine clock test value with the actual infinite Green
  integral. -/
theorem clockSourcePotential_eq_infinite_green
    (R T : ℝ) (hT : 0 < T) (hRT : R < T) (f : exitProbeSubmodule)
    (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0) :
    clockSourcePotential hH hLE hlam hLam A c e T f (sectionTwoPoint (c.map e e)) =
      ∫ p, exitProbePhysical f p ∂clockGreen hH hLE hlam hLam A c e he := by
  let ep := stripPoleFinite clockNormalizedInterval (clockPhysicalPole c e he) T hT
  have hv := nestedSourcePotential_eq_green A clockNormalizedInterval
    (clockEvolution hH hLE hlam hLam A c e) T f ep
  have hleft : clockSourcePotential hH hLE hlam hLam A c e T f
      (sectionTwoPoint (c.map e e)) = nestedSourcePotential clockNormalizedInterval
        (clockEvolution hH hLE hlam hLam A c e) T f ep.1 := by
    rw [clock_map_pole c e he]
    rfl
  have hr := stripGreenOfKernel_horizonRestriction clockNormalizedInterval
    (clockEvolution hH hLE hlam hLam A c e).2 T ep
  have hep : stripPoleInfinite clockNormalizedInterval T ep = clockPhysicalPole c e he :=
    Subtype.ext rfl
  have heq := congrArg (stripGreenOfKernel clockNormalizedInterval
    (clockEvolution hH hLE hlam hLam A c e).2 ⊤) hep
  have hm := (congrArg (fun μ : Measure Point => μ.restrict {p | p.time < T}) heq).trans
    (congrArg (fun μ : Measure Point => μ.restrict {p | p.time < T})
      (clockGreen_eq_stripGreenOfKernel hH hLE hlam hLam A c e he).symm)
  have hrestricted := hr.trans hm
  exact hleft.trans (hv.trans ((congrArg (fun μ : Measure Point =>
    ∫ p, exitProbePhysical f p ∂μ) hrestricted).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
      hz p (hRT.le.trans (not_lt.mp hp))))))

end

/-- The advancing-clock cone holds on the actual infinite physical Green measure. -/
theorem clock_forward_cone_infinite (e : StripPole c.activeInterval ⊤) :
    ∀ᵐ p ∂stripGreen hH hLE hlam hLam A c.activeInterval ⊤ e,
      p.time - e.1.time ≤ 2 * c.r ^ 2 * (c.map e.1 p).time := by
  apply stripGreen_infinite_ae_of_finite hH hLE hlam hLam A c.activeInterval e
  intro T ht
  exact (clock_forward_cone_finite hH hLE hlam hLam A c T
    (stripPoleFinite c.activeInterval e T ht)).2

/-- Compact nonnegative normalized interior tests satisfy the genuine infinite weighted identity. -/
theorem clock_weighted_test_infinite (e : Point) (he : e.velocity 0 ∈ c.active)
    (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆
      {p | 0 < p.time ∧ p.velocity 0 ∈ normalizedActive}) :
    (∫ p, clockWeightedProbe c e f p ∂stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩) =
      (|c.vbar| * c.r ^ 2) * ∫ p, exitProbePhysical f p
        ∂clockGreen hH hLE hlam hLam A c e he := by
  obtain ⟨R, hR, htimes, hz⟩ := clock_probe_cutoff f
  let ei : StripPole c.activeInterval ⊤ := ⟨e, WithTop.coe_lt_top _, he⟩
  let U := e.time + 2 * c.r ^ 2 * R + 1
  have hU : e.time < U := by
    dsimp [U]
    have hpositive : 0 < 2 * c.r ^ 2 * R :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos c.positive)) hR
    linarith
  let ep := stripPoleFinite c.activeInterval ei U hU
  have hs' : tsupport (exitProbePhysical f) ⊆
      {p | p.time < R + 1 ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier} := by
    intro p hp
    exact ⟨by linarith [htimes p hp], (hs hp).2⟩
  have hf := clock_weighted_test_finite hH hLE hlam hLam A c e R (R + 1) U
    (by linarith) (by dsimp [U]; linarith) ep rfl f hfn hs' hz
  have hv := clockSourcePotential_eq_infinite_green hH hLE hlam hLam A c e he R (R + 1)
    (by linarith) (by linarith) f hz
  have hr := stripGreen_finite_restrict_infinite hH hLE hlam hLam A c.activeInterval ei U hU
  have hstab : (∫ p, clockWeightedProbe c e f p
      ∂(stripGreen hH hLE hlam hLam A c.activeInterval ⊤ ei).restrict {p | p.time < U}) =
      ∫ p, clockWeightedProbe c e f p ∂stripGreen hH hLE hlam hLam A c.activeInterval ⊤ ei := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [clock_forward_cone_infinite hH hLE hlam hLam A c ei] with p hp hlate
    have hclock : R ≤ (c.map e p).time := by
      have hp' := hp
      have ht := not_lt.mp hlate
      have hsqr := sq_pos_of_pos c.positive
      dsimp [U] at ht
      nlinarith
    change |p.velocity 0| * exitProbePhysical f (c.map e p) = 0
    rw [hz _ hclock, mul_zero]
  exact hstab.symm.trans ((congrArg (fun μ : Measure Point =>
    ∫ p, clockWeightedProbe c e f p ∂μ) hr.symm).trans
      (hf.trans (congrArg (fun x : ℝ => (|c.vbar| * c.r ^ 2) * x) hv)))

section
open Green
open scoped ENNReal NNReal
/-- The actual normalized infinite Green measure has finite mass, by the interval density
  estimate. -/
instance clockNativeGreen_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    IsFiniteMeasure (clockNativeGreen hH hLE hlam hLam A c e he) := by
  obtain ⟨C, -, hc⟩ := Interval.interval_green_finite_mass hH hLE
    (3 * lam / 5) (3 * Lam) (9 / 25) 9 (3 / 2) (by positivity) (by norm_num)
  have hh := @hc (-3 / 4) (3 / 4) (by norm_num)
    (c.extendedCoefficient lam A.a e) c.extendedVectorDrift
    (c.extended_sourceSetting hlam hLam A e)
    (intervalDomain_measurable clockNormalizedInterval)
    (clockEvolution hH hLE hlam hLam A c e).1
    (clockEvolution hH hLE hlam hLam A c e).2
    (clockEvolution_spec hH hLE hlam hLam A c e) (by norm_num) 0
    (Measure.dirac (clockInitialState c e he)) isFiniteMeasure_dirac
    (clockNativeGreen hH hLE hlam hLam A c e he)
    (clockNativeGreen_spec hH hLE hlam hLam A c e he)
  exact ⟨hh.2⟩

/-- Finite mass survives the established physical coordinate map. -/
instance clockGreen_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    IsFiniteMeasure (clockGreen hH hLE hlam hLam A c e he) := by
  unfold clockGreen
  infer_instance

/-- The physical velocity weight is Borel. -/
theorem clock_velocity_weight_measurable :
    Measurable (fun p : Point => ENNReal.ofReal |p.velocity 0|) :=
  (((continuous_apply 0).comp continuous_velocity).abs.measurable).ennreal_ofReal

/-- The actual physical infinite Green has finite mass after weighting by velocity. -/
instance clockWeightedGreen_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    IsFiniteMeasure ((stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity (fun p => ENNReal.ofReal |p.velocity 0|)) := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  apply lt_of_le_of_lt
    (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (3 * |c.vbar| / 2)) ?_) ?_
  · filter_upwards [stripGreen_infinite_ae_future_carrier hH hLE hlam hLam A c.activeInterval
      ⟨e, WithTop.coe_lt_top _, he⟩] with p hp
    exact ENNReal.ofReal_le_ofReal (c.active_abs_bounds hp.2).2
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
end

section
open scoped ENNReal NNReal
/-- The normalized physical support is the open positive-time active strip. -/
def clockGreenSupport : Set Point := {p | 0 < p.time ∧ p.velocity 0 ∈ normalizedActive}

/-- The support used for determining the clock Green measure is open. -/
theorem isOpen_clockGreenSupport : IsOpen clockGreenSupport :=
  (isOpen_lt continuous_const continuous_time).inter
    (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity))

section
variable (e : Point) (he : e.velocity 0 ∈ c.active)

/-- The actual normalized Green is supported inside its positive-time active strip. -/
theorem clockGreen_ae_support :
    ∀ᵐ p ∂clockGreen hH hLE hlam hLam A c e he, p ∈ clockGreenSupport := by
  rw [ae_iff]
  have hh := reconstruction_green_infinite_zero_of_finite clockNormalizedInterval
    (clockEvolution hH hLE hlam hLam A c e) (clockPhysicalPole c e he)
    clockGreenSupportᶜ isOpen_clockGreenSupport.measurableSet.compl
  have hz := hh (fun T ht => by
    apply (ae_iff (p := fun p : Point => p ∈ clockGreenSupport)).mp
    filter_upwards [reconstruction_green_ae_time_gt clockNormalizedInterval
      (clockEvolution hH hLE hlam hLam A c e).2 T
      ⟨(clockPhysicalPole c e he).1, WithTop.coe_lt_coe.mpr ht,
        (clockPhysicalPole c e he).2.2⟩,
      stripGreenOfKernel_ae_mem_stripPast clockNormalizedInterval
        (clockEvolution hH hLE hlam hLam A c e).2 T
        ⟨(clockPhysicalPole c e he).1, WithTop.coe_lt_coe.mpr ht,
          (clockPhysicalPole c e he).2.2⟩] with p hp hq
    exact ⟨hp, hq.2⟩)
  exact (congrArg (fun μ : Measure Point => μ clockGreenSupportᶜ)
    (clockGreen_eq_stripGreenOfKernel hH hLE hlam hLam A c e he)).trans hz

/-- The weighted physical measure, pushed through the literal clock, has the same open support. -/
theorem clock_weighted_pushforward_ae_support :
    ∀ᵐ p ∂Measure.map (c.map e)
      ((stripGreen hH hLE hlam hLam A c.activeInterval ⊤
        ⟨e, WithTop.coe_lt_top _, he⟩).withDensity
        (fun p => ENNReal.ofReal |p.velocity 0|)), p ∈ clockGreenSupport := by
  apply (c.homeomorph e).measurableEmbedding.ae_map_iff.mpr
  apply (ae_withDensity_iff clock_velocity_weight_measurable).mpr
  filter_upwards [stripGreen_infinite_ae_future_carrier hH hLE hlam hLam A c.activeInterval
    ⟨e, WithTop.coe_lt_top _, he⟩,
    clock_forward_cone_infinite hH hLE hlam hLam A c
      ⟨e, WithTop.coe_lt_top _, he⟩] with p hp hc _
  refine ⟨?_, (c.mem_active_iff (p.velocity 0)).mp hp.2⟩
  change 0 < (c.map e p).time
  have hs := sq_pos_of_pos c.positive
  have ht := hp.1
  have hc' := hc
  nlinarith

/-- The literal position clock pushes velocity-weighted physical Green to the actual normalized
Green with factor exactly `|vbar| r²`. No density or analytic bridge is a premise. -/
theorem clock_green_pushforward :
    Measure.map (c.map e) ((stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity (fun p => ENNReal.ofReal |p.velocity 0|)) =
      ENNReal.ofReal (|c.vbar| * c.r ^ 2) • clockGreen hH hLE hlam hLam A c e he := by
  have hD :=
    mul_pos (abs_pos.mpr c.nonzero) (sq_pos_of_pos c.positive)
  have : IsFiniteMeasure ((stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity
      (fun p => ENNReal.ofReal |p.velocity 0|)) :=
    clockWeightedGreen_isFiniteMeasure hH hLE hlam hLam A c e he
  have := Measure.isFiniteMeasure_map
    ((stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity
      (fun p => ENNReal.ofReal |p.velocity 0|)) (c.map e)
  have := Measure.smul_finite (clockGreen hH hLE hlam hLam A c e he)
    (ENNReal.ofReal_ne_top : ENNReal.ofReal (|c.vbar| * c.r ^ 2) ≠ ⊤)
  apply nested_physical_measure_eq clockGreenSupport isOpen_clockGreenSupport
    (clock_weighted_pushforward_ae_support hH hLE hlam hLam A c e he)
    (Measure.ae_smul_measure (clockGreen_ae_support hH hLE hlam hLam A c e he) _)
  intro f hs hn
  have hmap := integral_map
    (μ := (stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity
      (fun p => ENNReal.ofReal |p.velocity 0|)) (c.continuous_map e).measurable.aemeasurable
    (exitProbePhysical_continuous_compact f).1.measurable.aestronglyMeasurable
  have hweight := integral_withDensity_eq_integral_toReal_smul
    (μ := stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩)
    clock_velocity_weight_measurable
    (Filter.Eventually.of_forall (fun p : Point => ENNReal.ofReal_lt_top))
    (fun p => exitProbePhysical f (c.map e p))
  have hweight' : (∫ p, exitProbePhysical f (c.map e p)
      ∂(stripGreen hH hLE hlam hLam A c.activeInterval ⊤
        ⟨e, WithTop.coe_lt_top _, he⟩).withDensity
        (fun p => ENNReal.ofReal |p.velocity 0|)) =
      ∫ p, clockWeightedProbe c e f p ∂stripGreen hH hLE hlam hLam A c.activeInterval ⊤
        ⟨e, WithTop.coe_lt_top _, he⟩ := by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, clockWeightedProbe]
      using hweight
  exact hmap.trans (hweight'.trans ((clock_weighted_test_infinite hH hLE hlam hLam A c e he
    f hn hs).trans (by rw [integral_smul_measure, ENNReal.toReal_ofReal hD.le]; rfl)))
end

end

section
open Green
open scoped ENNReal NNReal
/-- Native product coordinates become physical coordinates by exchanging the spatial fields. -/
def poleDensityPhysicalHomeomorph : (ℝ × Vec 1 × Vec 1) ≃ₜ Point :=
  ((Homeomorph.refl ℝ).prodCongr (Homeomorph.prodComm (Vec 1) (Vec 1))).trans
    (KineticPoint.homeomorphProd 1).symm

/-- The native-to-physical product coordinate map preserves the literal kinetic volume. -/
theorem poleDensityPhysical_volumePreserving :
    MeasurePreserving poleDensityPhysicalHomeomorph volume volume := by
  have hs : MeasurePreserving (Prod.map (id : ℝ → ℝ) Prod.swap)
      (volume : Measure (ℝ × Vec 1 × Vec 1)) volume :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  have hp : MeasurePreserving (KineticPoint.equivProd 1).symm volume volume :=
    ⟨KineticPoint.measurable_equivProd_symm 1, rfl⟩
  exact hp.comp hs

/-- The established Green elapsed-to-physical map is a measurable embedding at clock time zero. -/
theorem poleDensityElapsed_measurableEmbedding :
    MeasurableEmbedding (elapsedPhysicalPoint 0 (R := ⊤)) := by
  have he := (MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime ⊤)).prodMap
    (MeasurableEmbedding.id : MeasurableEmbedding (id : EvolutionAmbientState 1 → _))
  have hc := poleDensityPhysicalHomeomorph.measurableEmbedding.comp he
  have heq : (poleDensityPhysicalHomeomorph ∘
      Prod.map (Subtype.val : ElapsedTime ⊤ → ℝ) id) = elapsedPhysicalPoint 0 := by
    funext q
    apply (KineticPoint.equivProd 1).injective
    change (q.1.1, q.2.2, q.2.1) = (0 + q.1.1, q.2.2, q.2.1)
    rw [zero_add]
  exact heq ▸ hc

/-- Positive physical time is the exact range of the normalized Green carrier embedding. -/
theorem poleDensityElapsed_range :
    range (elapsedPhysicalPoint 0 (R := ⊤)) = {p : Point | 0 < p.time} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    change 0 < 0 + q.1.1
    simpa only [zero_add] using q.1.2.1
  · intro hp
    refine ⟨(⟨p.time, hp, ENNReal.ofReal_lt_top⟩, p.velocity, p.position), ?_⟩
    ext i <;> simp [elapsedPhysicalPoint]

/-- The Green Lebesgue reference maps to the literal positive-time physical Lebesgue restriction. -/
theorem poleDensityElapsed_map_volume :
    (greenLebesgue 1).map (elapsedPhysicalPoint 0) =
      (volume : Measure Point).restrict {p | 0 < p.time} := by
  have heq : elapsedPhysicalPoint 0 (R := ⊤) = poleDensityPhysicalHomeomorph ∘
      Prod.map (Subtype.val : ElapsedTime ⊤ → ℝ) id := by
    funext q
    apply (KineticPoint.equivProd 1).injective
    change (0 + q.1.1, q.2.2, q.2.1) = (q.1.1, q.2.2, q.2.1)
    rw [zero_add]
  have ht : (elapsedVolume ⊤).map (Subtype.val : ElapsedTime ⊤ → ℝ) =
      (volume : Measure ℝ).restrict (Ioi 0) := by
    have h := map_comap_subtype_coe (measurableSet_elapsedTime ⊤) (volume : Measure ℝ)
    have hs : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < (⊤ : ℝ≥0∞)} = Ioi 0 := by
      ext t
      simp only [ENNReal.ofReal_lt_top, and_true, mem_Ioi, mem_ofPred_eq]
    exact h.trans (congrArg (fun S : Set ℝ => volume.restrict S) hs)

  rw [heq, greenLebesgue, ← Measure.map_map poleDensityPhysicalHomeomorph.continuous.measurable
    (measurable_subtype_coe.prodMap measurable_id), ← Measure.map_prod_map _ _
      measurable_subtype_coe measurable_id, ht, Measure.map_id,
    Measure.restrict_prod_eq_prod_univ]
  have hr := poleDensityPhysicalHomeomorph.measurableEmbedding.restrict_map
    (volume : Measure (ℝ × Vec 1 × Vec 1)) {p | 0 < p.time}
  have hpre : poleDensityPhysicalHomeomorph ⁻¹' {p | 0 < p.time} =
      Ioi 0 ×ˢ (univ : Set (EvolutionAmbientState 1)) := by
    ext q
    change (0 < q.1) ↔ (0 < q.1 ∧ q.2 ∈ univ)
    simp only [mem_univ, and_true]
  exact (congrArg (fun s : Set (ℝ × EvolutionAmbientState 1) =>
    (volume.restrict s).map poleDensityPhysicalHomeomorph) hpre).symm.trans
      (hr.symm.trans (congrArg (fun μ : Measure Point => μ.restrict {p | 0 < p.time})
        poleDensityPhysical_volumePreserving.map_eq))
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
