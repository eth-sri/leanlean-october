module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRestart
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripCoordinates
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.FiniteUnionDomainsBorel
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelTheorem
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SingularGreenCutoffsScaling
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.HomogeneousReconstructionApproximation

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE
open Parabolic SectionTwo TheoremA Evolution
open scoped Topology
open HypoellipticAleksandrov MeasureTheory Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (R T : ℝ)

/-- The finite-horizon pole predicate is Borel in physical coordinates. -/
theorem measurableSet_finiteUnionPole (H : FiniteIntervalUnion) (T : ℝ) :
    MeasurableSet {p : Point | (p.time : WithTop ℝ) < T ∧ p.velocity 0 ∈ H.carrier} := by
  have ht : {p : Point | (p.time : WithTop ℝ) < T} = {p | p.time < T} := by
    ext p
    exact WithTop.coe_lt_coe
  rw [show {p : Point | (p.time : WithTop ℝ) < T ∧ p.velocity 0 ∈ H.carrier} =
    {p | (p.time : WithTop ℝ) < T} ∩ {p | p.velocity 0 ∈ H.carrier} from rfl, ht]
  exact (measurableSet_lt continuous_time.measurable measurable_const).inter
    (H.isOpen_carrier.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- The restart measure on valid larger-strip poles is the actual subtype pullback. -/
def finiteUnionRestartPoleMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ)
    (nu : Measure (FiniteUnionPole H1 (T : WithTop ℝ))) :
    Measure (FiniteUnionPole H2 (T : WithTop ℝ)) :=
  (finiteUnionRestartMeasure hH hLE hlam hLam A H1 H2 sMinus T nu).comap Subtype.val

/-- Subtype pullback preserves finiteness of the internal-exit measure. -/
instance finiteUnionRestartPoleMeasure_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ)
    (nu : Measure (FiniteUnionPole H1 (T : WithTop ℝ))) [IsFiniteMeasure nu] :
    IsFiniteMeasure (finiteUnionRestartPoleMeasure hH hLE hlam hLam A H1 H2 sMinus T nu) := by
  unfold finiteUnionRestartPoleMeasure
  infer_instance

/-- A physical ambient probe becomes the native packed probe after exchanging coordinates. -/
theorem nested_native_probe_packed (f : exitProbeSubmodule) :
    (exitProbePhysical f ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1 = f.1 := by
  funext x
  change f.1 (reconstructionPhysicalHomeomorph.symm
    (sectionTwoPoint (evolutionHomeomorph 1 x))) = f.1 x
  apply congrArg f.1
  change packPoint (evolutionHomeomorph 1 x).time
    (evolutionHomeomorph 1 x).position (evolutionHomeomorph 1 x).velocity = x
  change (evolutionHomeomorph 1).symm (evolutionHomeomorph 1 x) = x
  exact Homeomorph.symm_apply_apply _ _

/-- The native source has genuine global C-infinity regularity in product coordinates. -/
theorem nested_native_probe_raw_smooth (f : exitProbeSubmodule) :
    ContDiff ℝ (⊤ : ℕ∞) (rawLift (exitProbePhysical f ∘ sectionTwoPoint)) := by
  have hs := f.2.1.comp (evolutionProdCLE 1).symm.contDiff
  have heq : rawLift (exitProbePhysical f ∘ sectionTwoPoint) =
      f.1 ∘ (evolutionProdCLE 1).symm := by rfl
  rwa [← heq] at hs

section
variable (H : Interval) (T : ℝ)

/-- Native past membership is exactly physical time and physical velocity membership. -/
theorem nested_mem_native_past (p : Point) :
    sectionTwoPoint p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T ↔
      p.time < T ∧ p.velocity 0 ∈ H.carrier := by
  simp only [evolutionPastOpenCylinder, mem_ofPred_eq, mem_movingDomain_iff,
    sub_zero, intervalDomain,
    mem_oneDimensionalAxisBox_iff, vecOneCoordinate, Interval.carrier, sectionTwoPoint]

/-- Compact interior physical sources satisfy the hypotheses of the actual native Duhamel
  theorem. -/
theorem nested_native_probe_source_support (f : exitProbeSubmodule)
    (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}) :
    tsupport (exitProbePhysical f ∘ sectionTwoPoint) ⊆
      evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T := by
  intro p hp
  have hh := hs ((tsupport_comp_subset_preimage _ (continuous_sectionTwoPoint 1)) hp)
  have heq := nested_mem_native_past H T (sectionTwoPoint p)
  rw [sectionTwoPoint_involutive] at heq
  exact heq.mpr hh

end

/-- The physical compact-source potential is the actual native Duhamel integral after exchange. -/
def nestedSourcePotential (H : Interval) (E : StripEvolution H) (T : ℝ)
    (f : exitProbeSubmodule) : Point → ℝ :=
  duhamelPotential E.2 T (exitProbePhysical f ∘ sectionTwoPoint) ∘ sectionTwoPoint

/-- The compact-source potential has boundedness, physical C112 regularity and its true source
operator; none of those analytic conclusions is an input premise. -/
theorem nestedSourcePotential_regular_source
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (f : exitProbeSubmodule)
    (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ p, |nestedSourcePotential H E T f p| ≤ C) ∧
      IsKineticC112On (nestedSourcePotential H E T f)
        {p | p.time < T ∧ p.velocity 0 ∈ H.carrier} ∧
      (∀ p, p.time < T → p.velocity 0 ∈ H.carrier →
        forwardScalarOperator A.a (nestedSourcePotential H E T f) p = -exitProbePhysical f p) := by
  have hc := (exitProbePhysical_continuous_compact f).2.comp_homeomorph (sectionTwoHomeomorph 1)
  have hg := nested_native_probe_raw_smooth f
  have hu := nested_native_probe_source_support H T f hs
  obtain ⟨⟨-, C, hC, hb⟩, -, hsm, -, hop, -, -, -, -⟩ :=
    kinetic_duhamel hH (by omega) (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
      hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T (exitProbePhysical f ∘ sectionTwoPoint) (fun p => hfn _) hg hc hu
  refine ⟨⟨C, hC, fun p => hb _⟩, ?_, ?_⟩
  · have hD := isOpen_duhamelCylinder
      (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
      (show Continuous (fun _ : ℝ => (0 : Vec 1)) from continuous_const) T
    have hh := nested_physical_isKineticC112On hD hsm
    have hset : sectionTwoPoint ⁻¹'
        evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T =
        {p | p.time < T ∧ p.velocity 0 ∈ H.carrier} := by
      ext p
      exact nested_mem_native_past H T p
    rwa [hset] at hh
  · intro p ht hv
    have hp := hop (sectionTwoPoint p) ((nested_mem_native_past H T p).mpr ⟨ht, hv⟩)
    have hswap := reconstruction_scalar_operator_swap A.a (nestedSourcePotential H E T f)
      (sectionTwoPoint p)
    rw [sectionTwoPoint_involutive] at hswap
    have heq : nestedSourcePotential H E T f ∘ sectionTwoPoint =
        duhamelPotential E.2 T (exitProbePhysical f ∘ sectionTwoPoint) := by rfl
    rw [heq] at hswap
    rw [← hswap, hp]
    rfl

/-- Smooth native normalized potentials are smooth in literal physical scalar coordinates. -/
theorem clock_native_smooth_to_scalar (u : Point → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      {x : EvolutionVec 1 | (evolutionHomeomorph 1 x).position ∈
        intervalDomain clockNormalizedInterval}) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((u ∘ sectionTwoPoint) ∘ scalarPoint)
      {q : Fin 3 → ℝ | q 2 ∈ normalizedActive} := by
  let c : (Fin 3 → ℝ) → EvolutionVec 1 := fun q =>
    (evolutionProdCLE 1).symm (q 0, (fun _ => q 2), (fun _ => q 1))
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := (evolutionProdCLE 1).symm.contDiff.comp
    ((contDiff_apply ℝ ℝ (0 : Fin 3)).prodMk
      ((contDiff_pi.mpr (fun _ => contDiff_apply ℝ ℝ (2 : Fin 3))).prodMk
        (contDiff_pi.mpr (fun _ => contDiff_apply ℝ ℝ (1 : Fin 3)))))
  have he (q : Fin 3 → ℝ) : evolutionHomeomorph 1 (c q) = sectionTwoPoint (scalarPoint q) := by
    apply (KineticPoint.equivProd 1).injective
    change evolutionProdCLE 1 ((evolutionProdCLE 1).symm _) = _
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have hm : MapsTo c {q : Fin 3 → ℝ | q 2 ∈ normalizedActive}
      {x : EvolutionVec 1 | (evolutionHomeomorph 1 x).position ∈
        intervalDomain clockNormalizedInterval} := by
    intro q hq
    change (evolutionHomeomorph 1 (c q)).position ∈ intervalDomain clockNormalizedInterval
    rw [he q, intervalDomain, mem_oneDimensionalAxisBox_iff]
    exact hq
  have h := hu.comp hc.contDiffOn hm
  have heq : (u ∘ evolutionHomeomorph 1) ∘ c = (u ∘ sectionTwoPoint) ∘ scalarPoint := by grind
  rwa [heq] at h

/-- A native function zero on a late half-space has zero transported operator strictly inside it. -/
theorem clock_transport_operator_zero_after
    (B : FullKineticCoefficient 1) (b : Vec 1 → Vec 1) (u : Point → ℝ)
    (R : ℝ) (hz : ∀ p, R ≤ p.time → u p = 0) (p : Point) (hp : R < p.time) :
    transportedForwardOperator B b u p = 0 := by
  have ht : kineticTimeDerivative u p = 0 := by
    have hn : ∀ᶠ t in 𝓝 p.time, R < t := isOpen_Ioi.mem_nhds hp
    have heq : (fun t => u ⟨t, p.position, p.velocity⟩) =ᶠ[𝓝 p.time]
        (fun _ => (0 : ℝ)) := hn.mono (fun t ht => hz _ ht.le)
    change deriv (fun t => u ⟨t, p.position, p.velocity⟩) p.time = 0
    rw [heq.deriv_eq]
    exact deriv_const _ _
  have hgrad : (fun y : Vec 1 => kineticPositionGradient u ⟨p.time, y, p.velocity⟩) =
      fun _ => 0 := by
    funext y
    ext i
    have hi := Fin.eq_zero i
    subst i
    rw [kineticPositionGradient_scalar]
    have heq : (fun v : ℝ => u ⟨p.time, fun _ => v, p.velocity⟩) = fun _ => 0 :=
      funext (fun _ => hz _ hp.le)
    rw [heq]
    exact deriv_const _ _
  have hv : diffusedHessian u p 0 0 = 0 := by simp_all
  have hx : kineticVelocityGradient u p 0 = 0 := by
    rw [kineticVelocityGradient_scalar]
    have heq : (fun z : ℝ => u ⟨p.time, p.position, fun _ => z⟩) = fun _ => 0 :=
      funext (fun _ => hz _ hp.le)
    rw [heq]
    exact deriv_const _ _
  simp only [transportedForwardOperator_apply, matrixContraction, Fin.sum_univ_one,
    vecDot, ht, hv, hx, mul_zero, add_zero]

/-- The clock test is the genuine normalized killed Duhamel potential. -/
def clockSourcePotential
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (T : ℝ)
    (f : exitProbeSubmodule) : Point → ℝ :=
  duhamelPotential (clockEvolution hH hLE hlam hLam A c e).2 T
    (exitProbePhysical f ∘ sectionTwoPoint)

/-- The actual clock test is bounded, smooth on the whole normalized strip, vanishes late,
and solves the literal extended transported equation there. -/
theorem clockSourcePotential_regular (hRT : R < T)
    (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier})
    (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ p,
      |clockSourcePotential hH hLE hlam hLam A c e T f p| ≤ C) ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      ((clockSourcePotential hH hLE hlam hLam A c e T f ∘ sectionTwoPoint) ∘ scalarPoint)
      {q : Fin 3 → ℝ | q 2 ∈ normalizedActive} ∧
    (∀ p, R ≤ p.time → clockSourcePotential hH hLE hlam hLam A c e T f p = 0) ∧
    (∀ p, p.position ∈ intervalDomain clockNormalizedInterval →
      transportedForwardOperator (zIndependentCoefficient (c.extendedCoefficient lam A.a e))
        c.extendedVectorDrift (clockSourcePotential hH hLE hlam hLam A c e T f) p =
          -exitProbePhysical f (sectionTwoPoint p)) := by
  let E := clockEvolution hH hLE hlam hLam A c e
  have hsetting := c.extended_sourceSetting hlam hLam A e
  obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds (3 * lam / 5) (3 * Lam)
    (c.extendedCoefficient lam A.a e) hsetting.1
  have hgc := (exitProbePhysical_continuous_compact f).2.comp_homeomorph
    (sectionTwoHomeomorph 1)
  obtain ⟨⟨-, C, hC, hb⟩, -, hsm, -, hop, -, -, -, -⟩ :=
    kinetic_duhamel hH (by omega)
      (intervalDomain_admissible clockNormalizedInterval) (zeroCurve_piecewiseC1 1)
      (by positivity : 0 < 3 * lam / 5) (by linarith : 3 * lam / 5 ≤ 3 * Lam)
      (by norm_num : (0 : ℝ) < 9 / 25)
      (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) hBs hBsym hBell
      c.extendedVectorDrift hsetting.2.1 hsetting.2.2.2.2.1 E.1 E.2
      (clockEvolution_spec hH hLE hlam hLam A c e) T
      (exitProbePhysical f ∘ sectionTwoPoint) (fun p => hfn _)
      (nested_native_probe_raw_smooth f) hgc
      (nested_native_probe_source_support clockNormalizedInterval T f hs)
  have hzero : ∀ p, R ≤ p.time → duhamelPotential E.2 T
      (exitProbePhysical f ∘ sectionTwoPoint) p = 0 := by
    intro p hp
    exact clock_duhamel_zero_after E.2 T R (exitProbePhysical f ∘ sectionTwoPoint)
      (fun q hq => hz (sectionTwoPoint q) hq) p hp
  refine ⟨⟨C, hC, hb⟩,
    clock_native_smooth_to_scalar _
      (clock_native_smooth_of_zero_after _ R T hRT hsm hzero), hzero, ?_⟩
  intro p hp
  by_cases ht : p.time < T
  · exact hop p ⟨ht, mem_movingDomain_iff.mpr (by simpa using hp)⟩
  · have hRp : R < p.time := hRT.trans_le (not_lt.mp ht)
    exact (clock_transport_operator_zero_after _ _ _ R hzero p hRp).trans
      (by rw [hz (sectionTwoPoint p) hRp.le]; simp)

/-- Local and extended normalized operators agree on the normalized active strip. -/
theorem clock_extended_operator_eq {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (c : Clock) (e : Point) (u : Point → ℝ) (p : Point)
    (hp : p.position 0 ∈ normalizedActive) :
    transportedForwardOperator (c.normalizedCoefficient A.a e) c.normalizedDrift u p =
      transportedForwardOperator (zIndependentCoefficient (c.extendedCoefficient lam A.a e))
        c.extendedVectorDrift u p := by
  have hB : fullKineticCoefficientAt (c.normalizedCoefficient A.a e) p =
      fullKineticCoefficientAt (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) p := by
    ext i j
    exact (c.extendedDiffusion_eq A.a e p.time (p.position 0) hp).symm
  have hb : c.normalizedDrift p.position = c.extendedVectorDrift p.position := by
    ext i
    exact (c.extendedDrift_eq hp).symm
  rw [transportedForwardOperator_apply, transportedForwardOperator_apply, hB, hb]

/-- The actual normalized compact-source test obeys the exact physical weighted source equation. -/
theorem clockSourcePotential_physical_equation (hRT : R < T)
    (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier})
    (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0)
    (p : Point) (hp : p.velocity 0 ∈ c.active) :
    forwardScalarOperator A.a
      ((clockSourcePotential hH hLE hlam hLam A c e T f ∘ sectionTwoPoint) ∘ c.map e) p =
        -(|p.velocity 0| / (|c.vbar| * c.r ^ 2)) * exitProbePhysical f (c.map e p) := by
  obtain ⟨-, hsm, -, hop⟩ :=
    clockSourcePotential_regular hH hLE hlam hLam A c e R T hRT f hfn hs hz
  rw [c.conjugacy A.a e _ hsm p hp]
  have hi :=
    (c.mem_active_iff (p.velocity 0)).mp hp
  rw [clock_extended_operator_eq A c e _ _ hi]
  have heq : (clockSourcePotential hH hLE hlam hLam A c e T f ∘ sectionTwoPoint) ∘
      sectionTwoPoint = clockSourcePotential hH hLE hlam hLam A c e T f := by rfl
  rw [heq, hop]
  · rw [sectionTwoPoint_involutive]
    ring
  · rw [intervalDomain, mem_oneDimensionalAxisBox_iff]
    exact hi

/-- A compact physical probe has a strictly positive cutoff above its entire time support. -/
theorem clock_probe_cutoff (f : exitProbeSubmodule) :
    ∃ R : ℝ, 0 < R ∧
      (∀ p ∈ tsupport (exitProbePhysical f), p.time < R) ∧
      (∀ p, R ≤ p.time → exitProbePhysical f p = 0) := by
  have hc := (exitProbePhysical_continuous_compact f).2
  obtain ⟨b, hb⟩ := (hc.image continuous_time).bddAbove
  refine ⟨max b 0 + 1, by have := le_max_right b 0; linarith, ?_, ?_⟩
  · intro p hp
    have ht := hb (⟨p, hp, rfl⟩)
    have := le_max_left b 0
    linarith
  · intro p hp
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have ht := hb (⟨p, hs, rfl⟩)
    have := le_max_left b 0
    linarith

section
variable (H : Interval) (v : Vec 1)

/-- The native one-dimensional interval closure is exactly the physical scalar closed interval. -/
theorem nested_intervalDomain_closure_iff :
    v ∈ closure (intervalDomain H) ↔ H.lo ≤ v 0 ∧ v 0 ≤ H.hi := by
  let e := (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph
  have hset : intervalDomain H = e ⁻¹' Ioo H.lo H.hi := by
    ext w
    rw [intervalDomain, mem_oneDimensionalAxisBox_iff]
    rfl
  rw [hset, ← e.preimage_closure, closure_Ioo H.ordered.ne]
  rfl

/-- Either scalar endpoint is a genuine native velocity frontier point. -/
theorem nested_intervalDomain_frontier_of_endpoint
    (hv : v 0 = H.lo ∨ v 0 = H.hi) : v ∈ frontier (intervalDomain H) := by
  rw [frontier,
    (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)).interior_eq]
  refine ⟨(nested_intervalDomain_closure_iff H v).mpr ?_, ?_⟩
  · rcases hv with hv | hv <;> rw [hv]
    · exact ⟨le_rfl, H.ordered.le⟩
    · exact ⟨H.ordered.le, le_rfl⟩
  · intro hm
    have hb := mem_oneDimensionalAxisBox_iff.mp hm
    change H.lo < v 0 ∧ v 0 < H.hi at hb
    rcases hv with hv | hv <;> rw [hv] at hb
    · exact (lt_irrefl _ hb.1)
    · exact (lt_irrefl _ hb.2)

end

/-- Compact source potentials are continuous on the literal physical closed past and zero
on both terminal and lateral exits of their own interval. -/
theorem nestedSourcePotential_continuous_zero_exit
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (f : exitProbeSubmodule)
    (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}) :
    ContinuousOn (nestedSourcePotential H E T f)
      {p | p.time ≤ T ∧ p.velocity 0 ∈ Icc H.lo H.hi} ∧
    (∀ p, p.time = T → nestedSourcePotential H E T f p = 0) ∧
    (∀ p, p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi →
      nestedSourcePotential H E T f p = 0) := by
  have hgc := (exitProbePhysical_continuous_compact f).2.comp_homeomorph
    (sectionTwoHomeomorph 1)
  obtain ⟨-, -, -, -, -, hc, ht, hv, -⟩ :=
    kinetic_duhamel hH (by omega) (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
      hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T (exitProbePhysical f ∘ sectionTwoPoint) (fun p => hfn _)
      (nested_native_probe_raw_smooth f) hgc (nested_native_probe_source_support H T f hs)
  refine ⟨hc.comp (continuous_sectionTwoPoint 1).continuousOn ?_,
    fun p hp => ht (sectionTwoPoint p) hp, fun p hp => hv (sectionTwoPoint p) ?_⟩
  · intro p hp
    refine ⟨hp.1, ?_⟩
    rw [mem_closure_movingDomain_iff, sub_zero]
    exact (nested_intervalDomain_closure_iff H p.velocity).mpr hp.2
  · rw [mem_frontier_movingDomain_iff, sub_zero]
    exact nested_intervalDomain_frontier_of_endpoint H p.velocity hp

/-- Past closed-strip continuity and an earlier zero half-space give full closed-strip
  continuity. -/
theorem clock_continuous_of_zero_after (u : Point → ℝ) (R T : ℝ) (hRT : R < T)
    (hu : ContinuousOn u {p | p.time ≤ T ∧
      p.position ∈ closure (intervalDomain clockNormalizedInterval)})
    (hz : ∀ p, R ≤ p.time → u p = 0) :
    ContinuousOn u {p | p.position ∈ closure (intervalDomain clockNormalizedInterval)} := by
  intro p hp
  by_cases ht : p.time < T
  · apply (hu p ⟨ht.le, hp⟩).mono_of_mem_nhdsWithin
    have hn : ∀ᶠ q in 𝓝 p, q.time < T :=
      (isOpen_lt continuous_time continuous_const).mem_nhds ht
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hmem
    exact ⟨hq.le, hmem⟩
  · have hRp : R < p.time := hRT.trans_le (not_lt.mp ht)
    have hn : ∀ᶠ q in 𝓝 p, R < q.time :=
      (isOpen_lt continuous_const continuous_time).mem_nhds hRp
    have heq : u =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := hn.mono (fun q hq => hz q hq.le)
    exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt

/-- The actual normalized test is continuous on the full closed velocity strip and zero on
both lateral faces; the boundary conclusions come from the genuine Duhamel theorem. -/
theorem clockSourcePotential_boundary (hRT : R < T)
    (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier})
    (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0) :
    ContinuousOn (clockSourcePotential hH hLE hlam hLam A c e T f)
      {p | p.position ∈ closure (intervalDomain clockNormalizedInterval)} ∧
    (∀ p, p.position 0 = -3 / 4 ∨ p.position 0 = 3 / 4 →
      clockSourcePotential hH hLE hlam hLam A c e T f p = 0) := by
  let E := clockEvolution hH hLE hlam hLam A c e
  have hsetting := c.extended_sourceSetting hlam hLam A e
  obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds (3 * lam / 5) (3 * Lam)
    (c.extendedCoefficient lam A.a e) hsetting.1
  obtain ⟨-, -, -, -, -, hc, -, hv, -⟩ :=
    kinetic_duhamel hH (by omega)
      (intervalDomain_admissible clockNormalizedInterval) (zeroCurve_piecewiseC1 1)
      (by positivity : 0 < 3 * lam / 5) (by linarith : 3 * lam / 5 ≤ 3 * Lam)
      (by norm_num : (0 : ℝ) < 9 / 25)
      (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) hBs hBsym hBell
      c.extendedVectorDrift hsetting.2.1 hsetting.2.2.2.2.1 E.1 E.2
      (clockEvolution_spec hH hLE hlam hLam A c e) T
      (exitProbePhysical f ∘ sectionTwoPoint) (fun p => hfn _)
      (nested_native_probe_raw_smooth f)
      ((exitProbePhysical_continuous_compact f).2.comp_homeomorph (sectionTwoHomeomorph 1))
      (nested_native_probe_source_support clockNormalizedInterval T f hs)
  have hzero := (clockSourcePotential_regular hH hLE hlam hLam A c e R T hRT
    f hfn hs hz).2.2.1
  refine ⟨clock_continuous_of_zero_after _ R T hRT ?_ hzero, ?_⟩
  · apply hc.mono
    intro p hp
    refine ⟨hp.1, ?_⟩
    rw [mem_closure_movingDomain_iff, sub_zero]
    exact hp.2
  · intro p hp
    apply hv p
    rw [mem_frontier_movingDomain_iff, sub_zero]
    exact nested_intervalDomain_frontier_of_endpoint clockNormalizedInterval p.position hp

/-- Scalar-coordinate smoothness of a normalized test gives literal physical C112 smoothness
of its clock pullback throughout the physical active strip. -/
theorem clock_pullback_C112 (c : Clock) (e : Point) (h : Point → ℝ)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (h ∘ scalarPoint)
      {q : Fin 3 → ℝ | q 2 ∈ normalizedActive}) :
    IsKineticC112On (h ∘ c.map e) {p | p.velocity 0 ∈ c.active} := by
  let l : (ℝ × Vec 1 × Vec 1) → (Fin 3 → ℝ) := fun q =>
    ![q.1, q.2.1 0, q.2.2 0]
  have hl : ContDiff ℝ (⊤ : ℕ∞) l := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec 1 × Vec 1 => q.1)
      exact contDiff_fst
    · change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec 1 × Vec 1 => q.2.1 0)
      exact (contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.fst
    · change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec 1 × Vec 1 => q.2.2 0)
      exact (contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.snd
  have hm : MapsTo (c.mapCoordinates e ∘ l)
      (KineticPoint.equivProd 1 '' {p : Point | p.velocity 0 ∈ c.active})
      {q : Fin 3 → ℝ | q 2 ∈ normalizedActive} := by
    rintro q ⟨p, hp, rfl⟩
    change (c.map e (scalarPoint (l (KineticPoint.equivProd 1 p)))).velocity 0 ∈
      normalizedActive
    have heq : scalarPoint (l (KineticPoint.equivProd 1 p)) = p := by
      change scalarPoint (scalarCoordinates p) = p
      exact scalarPoint_coordinates p
    rw [heq]
    exact (c.mem_active_iff (p.velocity 0)).mp hp
  have hs := hh.comp ((c.mapCoordinates_smooth e).comp hl).contDiffOn hm
  have heq : (h ∘ scalarPoint) ∘ (c.mapCoordinates e ∘ l) =
      (h ∘ c.map e) ∘ (KineticPoint.equivProd 1).symm := by rfl
  apply nested_raw_isKineticC112On
    (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity))
  rwa [heq] at hs

section
variable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
include A

/-- A compact physical probe is bounded Borel data on the existing physical point carrier. -/
def nestedProbeDatum
    (f : exitProbeSubmodule) : BoundedBorel Point :=
  ⟨exitProbePhysical f, (exitProbePhysical_continuous_compact f).1.measurable, by
    obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
    exact ⟨max M 0, le_max_right _ _, fun p => (hM p).1.trans (le_max_left _ _)⟩⟩

/-- Every valid pole has the same actual Green integral as its compact-source Duhamel value. -/
theorem nestedSourcePotential_eq_green
    (H : Interval) (E : StripEvolution H) (T : ℝ) (f : exitProbeSubmodule)
    (e : StripPole H (T : WithTop ℝ)) :
    nestedSourcePotential H E T f e.1 =
      ∫ p, exitProbePhysical f p ∂stripGreenOfKernel H E.2 T e :=
  stripSourcePotential_eq_green H E.2 T (nestedProbeDatum A f) e

end

/-- The actual compact-source potential is globally Borel before any regularity argument. -/
theorem nestedSourcePotential_measurable (H : Interval) (E : StripEvolution H) (T : ℝ)
    (f : exitProbeSubmodule) : Measurable (nestedSourcePotential H E T f) := by
  exact (measurable_duhamelPotential E.2 (intervalDomain_measurable H) continuous_const T
    (exitProbePhysical f ∘ sectionTwoPoint)
    ((exitProbePhysical_continuous_compact f).1.measurable.comp
      (continuous_sectionTwoPoint 1).measurable)).comp
        (continuous_sectionTwoPoint 1).measurable

/-- Compact probes are integrable for every finite physical measure used in decomposition. -/
theorem nestedProbe_integrable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (f : exitProbeSubmodule) (μ : Measure Point) [IsFiniteMeasure μ] :
    Integrable (exitProbePhysical f) μ := by
  obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
  apply Integrable.mono' (integrable_const M)
    (exitProbePhysical_continuous_compact f).1.measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun p => by rw [Real.norm_eq_abs]; exact (hM p).1)

section
variable (H1 H2 : Interval) (hsub : H1.carrier ⊆ H2.carrier)
include hsub

/-- Smaller-strip interior points lie in the physical closed past of the larger interval. -/
theorem nested_strip_union_exit_subset_closed (sMinus T : ℝ) :
    reconstructionStrip H1 sMinus T ∪ reconstructionExit H1 sMinus T ⊆
      {p | p.time ≤ T ∧ p.velocity 0 ∈ Icc H2.lo H2.hi} := by
  have hcl : Icc H1.lo H1.hi ⊆ Icc H2.lo H2.hi := by
    have hc := closure_mono hsub
    change closure (Ioo H1.lo H1.hi) ⊆ closure (Ioo H2.lo H2.hi) at hc
    rwa [closure_Ioo H1.ordered.ne, closure_Ioo H2.ordered.ne] at hc
  intro p hp
  rcases hp with hp | hp
  · have hv := hsub hp.2.2
    exact ⟨hp.2.1.le, hv.1.le, hv.2.le⟩
  · rcases hp with hp | hp
    · exact ⟨hp.1.le, hcl hp.2⟩
    · refine ⟨hp.2.1.le, hcl ?_⟩
      rcases hp.2.2 with hv | hv <;> rw [hv]
      · exact ⟨le_rfl, H1.ordered.le⟩
      · exact ⟨H1.ordered.le, le_rfl⟩

/-- A valid smaller-interval pole is a valid larger-interval pole at the same physical point. -/
def nestedPoleInclusion
    (T : WithTop ℝ) (e : StripPole H1 T) : StripPole H2 T :=
  ⟨e.1, e.2.1, hsub e.2.2⟩

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
