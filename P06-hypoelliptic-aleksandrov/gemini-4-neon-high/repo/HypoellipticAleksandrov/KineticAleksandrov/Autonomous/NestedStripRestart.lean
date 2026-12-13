module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.FiniteUnionDomainsBorel
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.HomogeneousReconstructionApproximation
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EarlyExit
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripCoordinates
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open HypoellipticAleksandrov MeasureTheory Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

section
variable (H : FiniteIntervalUnion)

/-- Component face points remain boundary points of the entire open union. -/
theorem FiniteIntervalUnion.frontier_component_subset
    (i : Fin H.count) : frontier (H.component i).carrier ⊆ frontier H.carrier := by
  intro v hv
  rw [frontier, mem_sdiff, H.isOpen_carrier.interior_eq]
  refine ⟨closure_mono (H.component_subset i) (frontier_subset_closure hv), ?_⟩
  intro hmem
  obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
  by_cases hji : j = i
  · subst j
    exact disjoint_left.mp
      (disjoint_frontier_iff_isOpen.mpr (isOpen_Ioo)) hv hj
  · have hd := (H.disjoint (Ne.symm hji)).closure_left (isOpen_Ioo)
    exact disjoint_left.mp hd (frontier_subset_closure hv) hj

/-- The prescribed physical union exit has the true velocity frontier. -/
def finiteUnionExitSet (sMinus T : ℝ) : Set Point :=
  {p | p.time = T ∧ p.velocity 0 ∈ closure H.carrier} ∪
    {p | sMinus < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier H.carrier}

/-- Each interval exit lies on the union's prescribed exit. -/
theorem reconstructionExit_subset_finiteUnionExitSet
    (i : Fin H.count) (sMinus T : ℝ) :
    reconstructionExit (H.component i) sMinus T ⊆ finiteUnionExitSet H sMinus T := by
  intro p hp
  rcases hp with hp | hp
  · refine Or.inl ⟨hp.1, closure_mono (H.component_subset i) ?_⟩
    change p.velocity 0 ∈ closure (Ioo (H.component i).lo (H.component i).hi)
    rw [closure_Ioo (H.component i).ordered.ne]
    exact hp.2
  · refine Or.inr ⟨hp.1, hp.2.1, H.frontier_component_subset i ?_⟩
    change p.velocity 0 ∈ frontier (Ioo (H.component i).lo (H.component i).hi)
    rw [frontier_Ioo (H.component i).ordered]
    simpa only [mem_insert_iff, mem_singleton_iff] using hp.2.2

/-- The genuine union exit is Borel. -/
theorem measurableSet_finiteUnionExitSet (sMinus T : ℝ) :
    MeasurableSet (finiteUnionExitSet H sMinus T) := by
  unfold finiteUnionExitSet
  apply MeasurableSet.union
  · exact (isClosed_eq continuous_time continuous_const).measurableSet.inter
      (isClosed_closure.measurableSet.preimage
        (((continuous_apply 0).comp continuous_velocity).measurable))
  · convert ((isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isOpen_lt continuous_time continuous_const).measurableSet).inter
      (isClosed_frontier.measurableSet.preimage
        (((continuous_apply 0).comp continuous_velocity).measurable)) using 1
    ext p
    simp
    tauto

end

/-- The componentwise exit is supported on the actual union exit, with no lower-time defect. -/
theorem finiteUnionExit_compl_exit (H : FiniteIntervalUnion) (sMinus T : ℝ)
    (e : FiniteUnionPole H (T : WithTop ℝ)) (he : sMinus ≤ e.1.time) :
    finiteUnionExit hH hLE hlam hLam A H T e (finiteUnionExitSet H sMinus T)ᶜ = 0 := by
  have hp := (strip_exit_probability hH hLE hlam hLam A
    (H.component (finiteUnionPoleIndex H T e)) sMinus T
    (finiteUnionComponentPole H T e) he).2.1
  apply le_antisymm _ (zero_le)
  apply (measure_mono (compl_subset_compl.mpr
    (reconstructionExit_subset_finiteUnionExitSet H _ sMinus T))).trans
  exact le_of_eq hp

section
variable (H1 H2 : FiniteIntervalUnion)

/-- The internal restart boundary uses strict physical time and the larger open velocity set. -/
def finiteUnionInternalExit (sMinus T : ℝ) : Set Point :=
  {p | sMinus < p.time ∧ p.time < T ∧
    p.velocity 0 ∈ frontier H1.carrier ∩ H2.carrier}

/-- The internal restart boundary is part of the smaller strip's prescribed exit. -/
theorem finiteUnionInternalExit_subset_exit (sMinus T : ℝ) :
    finiteUnionInternalExit H1 H2 sMinus T ⊆ finiteUnionExitSet H1 sMinus T :=
  fun _ hp => Or.inr ⟨hp.1, hp.2.1, hp.2.2.1⟩

/-- The smaller exit is exactly the outer exit part plus the internal restart part. -/
theorem finiteUnionExitSet_nested_split
    (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ) :
    finiteUnionExitSet H1 sMinus T =
      (finiteUnionExitSet H1 sMinus T ∩ finiteUnionExitSet H2 sMinus T) ∪
        finiteUnionInternalExit H1 H2 sMinus T := by
  ext p
  constructor
  · intro hp
    rcases hp with hp | hp
    · exact Or.inl ⟨Or.inl hp, Or.inl ⟨hp.1, closure_mono hsub hp.2⟩⟩
    · by_cases hv : p.velocity 0 ∈ H2.carrier
      · exact Or.inr ⟨hp.1, hp.2.1, hp.2.2, hv⟩
      · refine Or.inl ⟨Or.inr hp, Or.inr ⟨hp.1, hp.2.1, ?_⟩⟩
        rw [frontier, H2.isOpen_carrier.interior_eq]
        exact ⟨closure_mono hsub (frontier_subset_closure hp.2.2), hv⟩
  · rintro (hp | hp)
    · exact hp.1
    · exact finiteUnionInternalExit_subset_exit H1 H2 sMinus T hp

/-- Outer prescribed exits and internal restart exits are disjoint. -/
theorem finiteUnionExitSet_disjoint_internal (sMinus T : ℝ) :
    Disjoint (finiteUnionExitSet H2 sMinus T) (finiteUnionInternalExit H1 H2 sMinus T) := by
  apply disjoint_left.mpr
  intro p hp hs
  rcases hp with hp | hp
  · exact (ne_of_lt hs.2.1) hp.1
  · exact disjoint_left.mp
      (disjoint_frontier_iff_isOpen.mpr H2.isOpen_carrier) hp.2.2 hs.2.2.2

/-- The internal restart set is Borel in physical coordinates. -/
theorem measurableSet_finiteUnionInternalExit (sMinus T : ℝ) :
    MeasurableSet (finiteUnionInternalExit H1 H2 sMinus T) := by
  unfold finiteUnionInternalExit
  convert ((isOpen_lt continuous_const continuous_time).measurableSet.inter
    (isOpen_lt continuous_time continuous_const).measurableSet).inter
    ((isClosed_frontier.measurableSet.inter H2.isOpen_carrier.measurableSet).preimage
      (((continuous_apply 0).comp continuous_velocity).measurable)) using 1
  ext p
  simp
  tauto

end

section
open scoped ENNReal
section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion)

/-- The componentwise union Green mixture is the actual measurable measure integral. -/
def finiteUnionGreenMixture (T : WithTop ℝ)
    (nu : Measure (FiniteUnionPole H T)) : Measure Point :=
  nu.bind (finiteUnionGreen hH hLE hlam hLam A H T)

/-- The componentwise union exit mixture is the same measurable integral of actual exits. -/
def finiteUnionExitMixture (T : ℝ)
    (nu : Measure (FiniteUnionPole H (T : WithTop ℝ))) : Measure Point :=
  nu.bind (finiteUnionExit hH hLE hlam hLam A H T)

/-- Union exit mixtures preserve the total mass of their finite source measure. -/
theorem finiteUnionExitMixture_mass (T : ℝ)
    (nu : Measure (FiniteUnionPole H (T : WithTop ℝ))) :
    finiteUnionExitMixture hH hLE hlam hLam A H T nu univ = nu univ := by
  unfold finiteUnionExitMixture
  rw [Measure.bind_apply MeasurableSet.univ
    (finiteUnionExit_measurable hH hLE hlam hLam A H T).aemeasurable]
  simp

end

/-- A finite source gives a finite actual union exit mixture. -/
instance finiteUnionExitMixture_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ)
    (nu : Measure (FiniteUnionPole H (T : WithTop ℝ))) [IsFiniteMeasure nu] :
    IsFiniteMeasure (finiteUnionExitMixture hH hLE hlam hLam A H T nu) :=
  ⟨by rw [finiteUnionExitMixture_mass]; exact measure_lt_top _ _⟩

/-- With the source support restored, the whole exit mixture sits on the prescribed exit. -/
theorem finiteUnionExitMixture_compl_exit (H : FiniteIntervalUnion) (sMinus T : ℝ)
    (nu : Measure (FiniteUnionPole H (T : WithTop ℝ)))
    (hnu : ∀ᵐ e ∂nu, sMinus < e.1.time) :
    finiteUnionExitMixture hH hLE hlam hLam A H T nu (finiteUnionExitSet H sMinus T)ᶜ = 0 := by
  unfold finiteUnionExitMixture
  rw [Measure.bind_apply
    (measurableSet_finiteUnionExitSet H sMinus T).compl
    (finiteUnionExit_measurable hH hLE hlam hLam A H T).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hnu] with e he
  exact finiteUnionExit_compl_exit hH hLE hlam hLam A H sMinus T e he.le

section
variable (lam : ℝ) (H : FiniteIntervalUnion)

/-- A finite union's mass constant depends only on its interval lengths and ellipticity. -/
def finiteUnionGreenMassBound : ℝ≥0∞ :=
  ∑ i : Fin H.count, ENNReal.ofReal (((H.component i).hi - (H.component i).lo) ^ 2 /
    (2 * lam))

/-- The geometric finite-union mass constant is finite. -/
theorem finiteUnionGreenMassBound_ne_top :
    finiteUnionGreenMassBound lam H ≠ ⊤ := by
  unfold finiteUnionGreenMassBound
  exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)

end

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : WithTop ℝ)

/-- Every actual union Green pole has the same uniform finite mass bound. -/
theorem finiteUnionGreen_mass_le
    (e : FiniteUnionPole H T) :
    finiteUnionGreen hH hLE hlam hLam A H T e univ ≤ finiteUnionGreenMassBound lam H := by
  let i := finiteUnionPoleIndex H T e
  let I := H.component i
  let ep := finiteUnionComponentPole H T e
  have hv := ep.2.2
  change I.lo < e.1.velocity 0 ∧ e.1.velocity 0 < I.hi at hv
  have hprod : (e.1.velocity 0 - I.lo) * (I.hi - e.1.velocity 0) ≤
      (I.hi - I.lo) ^ 2 := by nlinarith
  have hb := stripGreen_quadratic_mass hH hLE hlam hLam A I T ep
  apply hb.trans
  apply (show ENNReal.ofReal ((e.1.velocity 0 - I.lo) * (I.hi - e.1.velocity 0) /
    (2 * lam)) ≤ ENNReal.ofReal ((I.hi - I.lo) ^ 2 / (2 * lam)) from
    ENNReal.ofReal_le_ofReal
      ((div_le_div_iff_of_pos_right (by positivity : 0 < 2 * lam)).mpr hprod)).trans
  unfold finiteUnionGreenMassBound
  exact Finset.single_le_sum
    (f := fun j : Fin H.count => ENNReal.ofReal
      (((H.component j).hi - (H.component j).lo) ^ 2 / (2 * lam)))
    (fun _ _ => zero_le) (Finset.mem_univ i)

/-- The actual Green mixture has mass bounded linearly by source mass. -/
theorem finiteUnionGreenMixture_mass_le
    (nu : Measure (FiniteUnionPole H T)) :
    finiteUnionGreenMixture hH hLE hlam hLam A H T nu univ ≤
      finiteUnionGreenMassBound lam H * nu univ := by
  unfold finiteUnionGreenMixture
  rw [Measure.bind_apply MeasurableSet.univ
    (finiteUnionGreen_measurable hH hLE hlam hLam A H T).aemeasurable]
  calc
    _ ≤ ∫⁻ _x, finiteUnionGreenMassBound lam H ∂nu :=
      lintegral_mono (fun e => finiteUnionGreen_mass_le hH hLE hlam hLam A H T e)
    _ = _ := lintegral_const _

end

/-- A finite source has a finite actual Green mixture, including at infinite horizon. -/
instance finiteUnionGreenMixture_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : WithTop ℝ)
    (nu : Measure (FiniteUnionPole H T)) [IsFiniteMeasure nu] :
    IsFiniteMeasure (finiteUnionGreenMixture hH hLE hlam hLam A H T nu) := by
  constructor
  exact (finiteUnionGreenMixture_mass_le hH hLE hlam hLam A H T nu).trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (finiteUnionGreenMassBound_ne_top lam H))
      (measure_lt_top nu univ))
end

/-- Every infinite pole determines the same physical pole at any later finite terminal time. -/
def stripPoleFinite (H : Interval) (e : StripPole H ⊤) (T : ℝ) (hT : e.1.time < T) :
    StripPole H (T : WithTop ℝ) := ⟨e.1, WithTop.coe_lt_coe.mpr hT, e.2.2⟩

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (e : StripPole H ⊤)

/-- Every finite terminal Green measure is the physical-time restriction of the infinite one. -/
theorem stripGreen_finite_restrict_infinite
    (T : ℝ) (hT : e.1.time < T) :
    stripGreen hH hLE hlam hLam A H T (stripPoleFinite H e T hT) =
      (stripGreen hH hLE hlam hLam A H ⊤ e).restrict {p | p.time < T} :=
  stripGreenOfKernel_horizonRestriction H _ T (stripPoleFinite H e T hT)

/-- The actual infinite Green measure is the supremum over all later finite terminal times. -/
theorem stripGreen_infinite_eq_iSup :
    stripGreen hH hLE hlam hLam A H ⊤ e =
      ⨆ (T : ℝ) (hT : e.1.time < T),
        stripGreen hH hLE hlam hLam A H T (stripPoleFinite H e T hT) := by
  apply le_antisymm
  · apply Measure.le_iff.mpr
    intro B hB
    let t (n : ℕ) : ℝ := e.1.time + (n : ℝ) + 1
    let U (n : ℕ) : Set Point := {p | p.time < t n}
    have ht (n : ℕ) : e.1.time < t n := by grind
    have hm : Monotone (fun n => B ∩ U n) := by
      intro n m hnm p hp
      refine ⟨hp.1, ?_⟩
      have hn : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
      have hp' : p.time < e.1.time + (n : ℝ) + 1 := hp.2
      change p.time < e.1.time + (m : ℝ) + 1
      linarith
    have hun : (⋃ n, B ∩ U n) = B := by
      ext p
      constructor
      · intro hp
        obtain ⟨n, hn⟩ := mem_iUnion.mp hp
        exact hn.1
      · intro hp
        obtain ⟨n, hn⟩ := exists_nat_gt (p.time - e.1.time)
        apply mem_iUnion.mpr
        refine ⟨n, hp, ?_⟩
        change p.time < e.1.time + (n : ℝ) + 1
        linarith
    conv_lhs => rw [← hun, hm.measure_iUnion]
    apply iSup_le
    intro n
    have hr := stripGreen_finite_restrict_infinite hH hLE hlam hLam A H e (t n) (ht n)
    have heq := congrArg (fun μ : Measure Point => μ B) hr
    rw [Measure.restrict_apply hB] at heq
    rw [← heq]
    have hle : stripGreen hH hLE hlam hLam A H (t n)
        (stripPoleFinite H e (t n) (ht n)) ≤
          ⨆ (T : ℝ) (hT : e.1.time < T),
            stripGreen hH hLE hlam hLam A H T (stripPoleFinite H e T hT) :=
      le_iSup_of_le (t n) (le_iSup_of_le (ht n) le_rfl)
    exact Measure.le_iff.mp hle B hB
  · apply iSup_le
    intro T
    apply iSup_le
    intro hT
    rw [stripGreen_finite_restrict_infinite hH hLE hlam hLam A H e T hT]
    exact Measure.restrict_le_self

end

section
open SectionTwo TheoremA Evolution
/-- A compact probe supported before R has zero operator at every time at least R. -/
theorem infinite_probe_operator_zero_after {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (f : exitProbeSubmodule) (R : ℝ)
    (hs : tsupport f.1 ⊆ {x | timeCoord 1 x < R}) (p : Point) (hp : R ≤ p.time) :
    forwardScalarOperator A.a (exitProbePhysical f) p = 0 := by
  rw [exitProbePhysical_operator]
  apply reconstruction_operator_zero_off_tsupport
  intro hx
  have ht := hs hx
  change p.time < R at ht
  exact (not_lt_of_ge hp) ht

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (e : StripPole H ⊤)

/-- The source integral of an early supported probe is independent of any later horizon. -/
theorem infinite_probe_source_integral
    (T : ℝ) (hT : e.1.time < T) (R : ℝ) (hRT : R ≤ T)
    (f : exitProbeSubmodule) (hs : tsupport f.1 ⊆ {x | timeCoord 1 x < R}) :
    (∫ p, forwardScalarOperator A.a (exitProbePhysical f) p
      ∂stripGreen hH hLE hlam hLam A H T (stripPoleFinite H e T hT)) =
    ∫ p, forwardScalarOperator A.a (exitProbePhysical f) p
      ∂stripGreen hH hLE hlam hLam A H ⊤ e := by
  rw [stripGreen_finite_restrict_infinite]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
    infinite_probe_operator_zero_after A f R hs p (hRT.trans (not_lt.mp hp)))

/-- Finite exit measures have the same compact probe integrals before both horizons. -/
theorem infinite_exit_probe_consistency
    (T1 T2 : ℝ) (hT1 : e.1.time < T1) (hT2 : e.1.time < T2)
    (R : ℝ) (hR1 : R ≤ T1) (hR2 : R ≤ T2)
    (f : exitProbeSubmodule) (hs : tsupport f.1 ⊆ {x | timeCoord 1 x < R}) :
    (∫ p, exitProbePhysical f p
      ∂stripExit hH hLE hlam hLam A H T1 (stripPoleFinite H e T1 hT1)) =
    ∫ p, exitProbePhysical f p
      ∂stripExit hH hLE hlam hLam A H T2 (stripPoleFinite H e T2 hT2) := by
  have hi (T : ℝ) (ht : e.1.time < T) :
      (∫ p, exitProbePhysical f p
        ∂stripExit hH hLE hlam hLam A H T (stripPoleFinite H e T ht)) =
      exitProbePhysical f e.1 + ∫ p, forwardScalarOperator A.a (exitProbePhysical f) p
        ∂stripGreen hH hLE hlam hLam A H T (stripPoleFinite H e T ht) :=
    stripExitOfRealization_probe_integral hH hlam hLam A H _
      (stripEvolution_spec hH hLE hlam hLam A H) T (stripPoleFinite H e T ht) f
  rw [hi T1 hT1, hi T2 hT2,
    infinite_probe_source_integral hH hLE hlam hLam A H e T1 hT1 R hR1 f hs,
    infinite_probe_source_integral hH hLE hlam hLam A H e T2 hT2 R hR2 f hs]

/-- Equality of early probe integrals gives exact equality of the restricted physical exits. -/
theorem stripExit_horizon_consistency
    (T1 T2 : ℝ) (hT1 : e.1.time < T1) (hT2 : e.1.time < T2)
    (R : ℝ) (hR1 : R ≤ T1) (hR2 : R ≤ T2) :
    (stripExit hH hLE hlam hLam A H T1 (stripPoleFinite H e T1 hT1)).restrict
      {p | p.time < R} =
    (stripExit hH hLE hlam hLam A H T2 (stripPoleFinite H e T2 hT2)).restrict
      {p | p.time < R} := by
  let Ω (T : ℝ) (ht : e.1.time < T) :=
    stripExit hH hLE hlam hLam A H T (stripPoleFinite H e T ht)
  let U : Set (EvolutionVec 1) := {x | timeCoord 1 x < R}
  have hU : IsOpen U := isOpen_lt (timeCoord 1).continuous continuous_const
  let ν (T : ℝ) (ht : e.1.time < T) :=
    ((Ω T ht).map reconstructionPhysicalHomeomorph.symm).restrict U
  have hν (T : ℝ) (ht : e.1.time < T) : IsFiniteMeasure (ν T ht) := by
    dsimp only [ν, Ω]
    infer_instance
  let (T : ℝ) (ht : e.1.time < T) : IsFiniteMeasure (ν T ht) := hν T ht
  have hin (T : ℝ) (ht : e.1.time < T) (f : exitProbeSubmodule)
      (hs : tsupport f.1 ⊆ U) :
      (∫ x, f.1 x ∂ν T ht) = ∫ p, exitProbePhysical f p ∂Ω T ht := by
    dsimp only [ν]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))),
      integral_map reconstructionPhysicalHomeomorph.symm.continuous.measurable.aemeasurable
        f.2.1.continuous.measurable.aestronglyMeasurable]
    rfl
  have htest (f : EvolutionVec 1 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
      (hc : HasCompactSupport f) (hs : tsupport f ⊆ U) :
      (∫ x, f x ∂ν T1 hT1) = ∫ x, f x ∂ν T2 hT2 := by
    let F : exitProbeSubmodule := ⟨f, hf, hc⟩
    rw [hin T1 hT1 F hs, hin T2 hT2 F hs]
    exact infinite_exit_probe_consistency hH hLE hlam hLam A H e
      T1 T2 hT1 hT2 R hR1 hR2 F hs
  have heq : ν T1 hT1 = ν T2 hT2 := by
    apply le_antisymm
    · apply measure_le_of_smooth_integral_le hU
        (by simp only [ν, Measure.restrict_restrict hU.measurableSet, inter_self])
      intro f hf hc hs _
      exact (htest f hf hc hs).le
    · apply measure_le_of_smooth_integral_le hU
        (by simp only [ν, Measure.restrict_restrict hU.measurableSet, inter_self])
      intro f hf hc hs _
      exact (htest f hf hc hs).symm.le
  have hmap (T : ℝ) (ht : e.1.time < T) :
      (ν T ht).map reconstructionPhysicalHomeomorph = (Ω T ht).restrict {p | p.time < R} := by
    dsimp only [ν]
    rw [Measure.restrict_map reconstructionPhysicalHomeomorph.symm.continuous.measurable
      hU.measurableSet, Measure.map_map reconstructionPhysicalHomeomorph.continuous.measurable
        reconstructionPhysicalHomeomorph.symm.continuous.measurable]
    have hid : reconstructionPhysicalHomeomorph ∘ reconstructionPhysicalHomeomorph.symm =
        (id : Point → Point) := funext reconstructionPhysicalHomeomorph.apply_symm_apply
    rw [hid, Measure.map_id]
    rfl
  have hh := congrArg (fun μ : Measure (EvolutionVec 1) =>
    μ.map reconstructionPhysicalHomeomorph) heq
  rw [hmap T1 hT1, hmap T2 hT2] at hh
  exact hh
end

end

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (e : StripPole H ⊤)

/-- An almost-everywhere property of all finite Green measures holds for their actual infinite
  limit. -/
theorem stripGreen_infinite_ae_of_finite
    (P : Point → Prop)
    (hP : ∀ T : ℝ, ∀ ht : e.1.time < T,
      ∀ᵐ p ∂stripGreen hH hLE hlam hLam A H T (stripPoleFinite H e T ht), P p) :
    ∀ᵐ p ∂stripGreen hH hLE hlam hLam A H ⊤ e, P p := by
  let t (n : ℕ) := e.1.time + (n : ℝ) + 1
  have ht (n : ℕ) : e.1.time < t n := by grind
  have hn (n : ℕ) : ∀ᵐ p ∂stripGreen hH hLE hlam hLam A H ⊤ e,
      p.time < t n → P p := by
    apply (ae_restrict_iff'
      (isOpen_lt continuous_time continuous_const).measurableSet).mp
    have hr := stripGreen_finite_restrict_infinite hH hLE hlam hLam A H e (t n) (ht n)
    exact hr ▸ hP (t n) (ht n)
  filter_upwards [ae_all_iff.mpr hn] with p hp
  obtain ⟨n, hn⟩ := exists_nat_gt (p.time - e.1.time)
  apply hp n
  linarith

/-- Actual infinite Green measure is strictly future supported inside the velocity interval. -/
theorem stripGreen_infinite_ae_future_carrier :
    ∀ᵐ p ∂stripGreen hH hLE hlam hLam A H ⊤ e,
      e.1.time < p.time ∧ p.velocity 0 ∈ H.carrier := by
  apply stripGreen_infinite_ae_of_finite hH hLE hlam hLam A H e
  intro T ht
  filter_upwards [reconstruction_green_ae_time_gt H
    (stripEvolution hH hLE hlam hLam A H).2 T (stripPoleFinite H e T ht),
    stripGreenOfKernel_ae_mem_stripPast H (stripEvolution hH hLE hlam hLam A H).2 T
      (stripPoleFinite H e T ht)] with p hp hq
  exact ⟨hp, hq.2⟩

end

section
open Parabolic
/-- The actual reconstruction of a compact probe has a uniform closed-slab bound and
the actual exit representation at every pole in that slab. -/
theorem exists_nested_homogeneous_potential (H : Interval) (sMinus T : ℝ) (hT : sMinus < T)
    (f : exitProbeSubmodule) :
    ∃ u : Point → ℝ,
      IsKineticC112On u (reconstructionStrip H (sMinus - 1) T) ∧
      (∀ p ∈ reconstructionStrip H (sMinus - 1) T, forwardScalarOperator A.a u p = 0) ∧
      ContinuousOn u (reconstructionClosedSlab H sMinus T) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ reconstructionClosedSlab H sMinus T, |u p| ≤ C) ∧
      EqOn u (exitProbePhysical f) (reconstructionExit H (sMinus - 1) T) ∧
      (∀ e : StripPole H (T : WithTop ℝ), sMinus ≤ e.1.time →
        u e.1 = ∫ p, exitProbePhysical f p ∂stripExit hH hLE hlam hLam A H T e) := by
  let E := stripEvolution hH hLE hlam hLam A H
  have hE := stripEvolution_spec hH hLE hlam hLam A H
  have hphi := exitProbePhysical_isKineticC112On f
    (reconstructionStrip H (sMinus - 1) T) (isOpen_reconstructionStrip H _ T)
  obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
  have hb : ∃ M : ℝ, ∀ p ∈ reconstructionStrip H (sMinus - 1) T,
      |exitProbePhysical f p| ≤ M ∧
        |forwardScalarOperator A.a (exitProbePhysical f) p| ≤ M := ⟨M, fun p _ => hM p⟩
  obtain ⟨u, hform, hu, hop, hc, htrace⟩ := strip_bounded_source_reconstruction
    hH hlam hLam A H E hE (sMinus - 1) T (exitProbePhysical f) hphi
      (exitProbePhysical_continuous_compact f).1.continuousOn hb
  let p : Point := ⟨sMinus, 0, fun _ => (H.lo + H.hi) / 2⟩
  have hv : p.velocity 0 ∈ H.carrier := by
    change H.lo < (H.lo + H.hi) / 2 ∧ (H.lo + H.hi) / 2 < H.hi
    constructor <;> linarith [H.ordered]
  let e : StripPole H (T : WithTop ℝ) := ⟨p, WithTop.coe_lt_coe.mpr hT, hv⟩
  have he : sMinus - 1 < e.1.time := by change sMinus - 1 < sMinus; linarith
  have hbound := reconstruction_uniform_bound H E A (sMinus - 1) T e he
    (exitProbePhysical f) u hphi hb hform hc
  refine ⟨u, nested_raw_isKineticC112On (isOpen_reconstructionStrip H _ T) hu,
    hop, hc.mono (reconstructionClosedSlab_subset_strip_union_exit H he),
    hbound, htrace, ?_⟩
  intro ep hep
  have hepl : sMinus - 1 < ep.1.time := by linarith
  have hvalue := stripExitOfRealization_probe_integral hH hlam hLam A H E hE T ep f
  have hformula := hform ep hepl
  rw [integral_neg] at hformula
  change (∫ p, exitProbePhysical f p ∂stripExit hH hLE hlam hLam A H T ep) =
    exitProbePhysical f ep.1 + ∫ p, forwardScalarOperator A.a (exitProbePhysical f) p
      ∂stripGreenOfKernel H E.2 T ep at hvalue
  linarith
end

section
variable (H1 H2 : FiniteIntervalUnion) (hsub : H1.carrier ⊆ H2.carrier) (T : WithTop ℝ)

/-- Include a smaller-union pole into the larger union at the identical physical point. -/
def finiteUnionNestedPoleInclusion
    (e : FiniteUnionPole H1 T) : FiniteUnionPole H2 T :=
  ⟨e.1, e.2.1, hsub e.2.2⟩

/-- The pole inclusion is Borel; it does not alter time, position or velocity. -/
theorem measurable_finiteUnionNestedPoleInclusion :
    Measurable (finiteUnionNestedPoleInclusion H1 H2 hsub T) :=
  measurable_subtype_coe.subtype_mk

end

/-- The internal restart measure is precisely the actual smaller exit restricted to Sigma. -/
def finiteUnionRestartMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ)
    (nu : Measure (FiniteUnionPole H1 (T : WithTop ℝ))) : Measure Point :=
  (finiteUnionExitMixture hH hLE hlam hLam A H1 T nu).restrict
    (finiteUnionInternalExit H1 H2 sMinus T)

/-- Internal restart measures of finite sources are finite. -/
instance finiteUnionRestartMeasure_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ)
    (nu : Measure (FiniteUnionPole H1 (T : WithTop ℝ))) [IsFiniteMeasure nu] :
    IsFiniteMeasure (finiteUnionRestartMeasure hH hLE hlam hLam A H1 H2 sMinus T nu) := by
  unfold finiteUnionRestartMeasure
  infer_instance

/-- Every restart occurs strictly after the common lower time and inside the larger velocity set. -/
theorem finiteUnionRestartMeasure_ae_valid (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ)
    (nu : Measure (FiniteUnionPole H1 (T : WithTop ℝ))) :
    ∀ᵐ p ∂finiteUnionRestartMeasure hH hLE hlam hLam A H1 H2 sMinus T nu,
      sMinus < p.time ∧ p.time < T ∧ p.velocity 0 ∈ H2.carrier := by
  unfold finiteUnionRestartMeasure
  filter_upwards [ae_restrict_mem
    (measurableSet_finiteUnionInternalExit H1 H2 sMinus T)] with p hp
  exact ⟨hp.1, hp.2.1, hp.2.2.2⟩

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
