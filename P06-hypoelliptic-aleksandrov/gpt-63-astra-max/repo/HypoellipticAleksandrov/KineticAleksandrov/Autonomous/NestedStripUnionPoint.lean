module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripIntervalRestart
import Mathlib.Topology.Connected.Basic

/-! # Actual homogeneous larger-exit potentials satisfy the smaller exit equation -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov Parabolic

/-! # Closed-slab measurability and actual exit integrability -/

/-- Smaller exits lie in the genuine larger closed future slab. -/
theorem nested_exit_ae_larger_slab
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H1 H2
    (hsub : H1.carrier ⊆ H2.carrier) sMinus T
    e (he : sMinus ≤ e.1.time) :
    ∀ᵐ p ∂stripExit hlam hLam A H1 T e,
      p ∈ reconstructionClosedSlab H2 sMinus T := by
  have hcl : Icc H1.lo H1.hi ⊆ Icc H2.lo H2.hi := by
    have h := closure_mono hsub
    change closure (Ioo H1.lo H1.hi) ⊆ closure (Ioo H2.lo H2.hi) at h
    rwa [closure_Ioo H1.ordered.ne, closure_Ioo H2.ordered.ne] at h
  filter_upwards [stripExitOfRealization_ae_closed_future hlam hLam A H1 _
    (stripEvolution_spec hlam hLam A H1) T e] with p hp
  exact ⟨he.trans hp.1, hp.2.1, hcl hp.2.2⟩

/-! # Exact terminal, outer-lateral and internal-lateral interval exit splitting -/

/-- The literal interval exit boundary is Borel in physical coordinates. -/
theorem measurableSet_nestedIntervalExit H sMinus T :
    MeasurableSet (reconstructionExit H sMinus T) := by
  have hv : Measurable (fun p : Point => p.velocity 0) :=
    ((continuous_apply 0).comp continuous_velocity).measurable
  exact ((measurableSet_eq_fun continuous_time.measurable measurable_const).inter
    (measurableSet_Icc.preimage hv)).union
    ((measurableSet_lt measurable_const continuous_time.measurable).inter
      ((measurableSet_lt continuous_time.measurable measurable_const).inter
        ((measurableSet_eq_fun hv measurable_const).union
          (measurableSet_eq_fun hv measurable_const))))

/-! # Exact nested exit decomposition on arbitrary compact ambient probes -/

/-- The actual larger exit mixture restarted from the smaller internal boundary. -/
def nestedIntervalRestartExit
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) : Measure Point :=
  (nestedIntervalRestartPoles hlam hLam A H1 H2 sMinus T e).bind
    (stripExit hlam hLam A H2 T)

/-- The actual restarted exit mixture is finite. -/
instance nestedIntervalRestartExit_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) :
    IsFiniteMeasure (nestedIntervalRestartExit hlam hLam A H1 H2 sMinus T e) := by
  constructor
  unfold nestedIntervalRestartExit
  rw [Measure.bind_apply MeasurableSet.univ
    (stripExit_measurable hlam hLam A H2 T).aemeasurable]
  simp only [stripExit_mass_one, lintegral_const, one_mul]
  exact measure_lt_top _ _

/-- Every compact probe satisfies the literal larger-exit equals outer-exit plus restart
  identity. -/
theorem nestedIntervalExit_probe_identity
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H1 H2
    hsub sMinus T
    e (he : sMinus < e.1.time)
    f :
    (∫ p, exitProbePhysical f p ∂stripExit hlam hLam A H2 T
      (nestedPoleInclusion H1 H2 hsub T e)) =
      (∫ p, exitProbePhysical f p ∂(stripExit hlam hLam A H1 T e).restrict
        (reconstructionExit H2 sMinus T)) +
      ∫ p, exitProbePhysical f p
        ∂nestedIntervalRestartExit hlam hLam A H1 H2 sMinus T e := by
  have ht := WithTop.coe_lt_coe.mp e.2.1
  obtain ⟨u, hu, hop, hc, ⟨C, hC, hb⟩, htrace, hrep⟩ :=
    exists_nested_homogeneous_potential hlam hLam A H2 sMinus T (he.trans ht) f
  have hi : reconstructionStrip H1 sMinus T ⊆ reconstructionStrip H2 (sMinus - 1) T := by
    intro p hp
    exact ⟨by linarith [hp.1], hp.2.1, hsub hp.2.2⟩
  have hclosed : reconstructionStrip H1 sMinus T ∪ reconstructionExit H1 sMinus T ⊆
      reconstructionClosedSlab H2 sMinus T := by
    intro p hp
    refine ⟨?_, (nested_strip_union_exit_subset_closed H1 H2 hsub sMinus T hp)⟩
    rcases hp with hp | hp
    · exact hp.1.le
    · rcases hp with hp | hp
      · grind
      · exact hp.1.le
  have hid := strip_identity_C112 hlam hLam A H1 sMinus T (he.trans ht)
    e he u ⟨hu.1.mono hi, fun p hp => hu.2.1 p (hi hp),
      fun p hp => hu.2.2.1 p (hi hp), fun p hp => hu.2.2.2.1 p (hi hp),
      hu.2.2.2.2.1.mono hi, hu.2.2.2.2.2.1.mono hi,
      hu.2.2.2.2.2.2.1.mono hi, hu.2.2.2.2.2.2.2.mono hi⟩ (hc.mono hclosed) (by
      refine ⟨C, fun p hp => ⟨hb p (hclosed (Or.inl hp)), ?_⟩⟩
      grind)
  have hz : (fun p => forwardScalarOperator A.a u p) =ᵐ[
      stripGreen hlam hLam A H1 T e] fun _ => 0 := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H1
      (stripEvolution hlam hLam A H1).2 T e,
      reconstruction_green_ae_time_gt H1 (stripEvolution hlam hLam A H1).2 T e]
      with p hp hpt
    apply hop
    exact hi ⟨he.trans hpt, hp⟩
  rw [integral_congr_ae hz, integral_zero, sub_zero] at hid
  have hb : ∃ C, 0 ≤ C ∧ ∀ p ∈ reconstructionClosedSlab H2 sMinus T, |u p| ≤ C := ⟨C, hC, hb⟩
  have hid : (∫ p, exitProbePhysical f p ∂stripExit hlam hLam A H2 T (nestedPoleInclusion H1 H2 hsub T e)) = ∫ p, u p ∂stripExit hlam hLam A H1 T e := by
    rw [← hrep (nestedPoleInclusion H1 H2 hsub T e) he.le]
    exact hid
  let μ := stripExit hlam hLam A H1 T e
  let τ := nestedIntervalRestartPoles hlam hLam A H1 H2 sMinus T e
  have hi : Integrable u μ := by
    have hs := nested_exit_ae_larger_slab hlam hLam A H1 H2 hsub sMinus T e he.le
    obtain ⟨C, -, hC⟩ := hb
    have hm := hc.aestronglyMeasurable (show IsClosed (reconstructionClosedSlab H2 sMinus T) from by
        exact (isClosed_le continuous_const continuous_time).inter
          ((isClosed_le continuous_time continuous_const).inter (isClosed_Icc.preimage
            ((continuous_apply 0).comp continuous_velocity)))).measurableSet
      (μ := μ)
    rw [(Measure.restrict_eq_self_of_ae_mem hs)] at hm
    apply Integrable.mono' (integrable_const C) hm
    filter_upwards [hs] with p hp
    exact hC p hp
  have nestedIntervalExit_boundary_split :
    stripExit hlam hLam A H1 T e =
    (stripExit hlam hLam A H1 T e).restrict (reconstructionExit H2 sMinus T) +
    (stripExit hlam hLam A H1 T e).restrict
      (nestedIntervalInternalExit H1 H2 sMinus T) := by
    let μ := stripExit hlam hLam A H1 T e
    have heq : (reconstructionExit H2 sMinus T)ᶜ =ᵐ[μ]
        nestedIntervalInternalExit H1 H2 sMinus T := by
      filter_upwards [((strip_exit_probability hlam hLam A H1 sMinus T e he.le).2.1)] with p hp
      exact propext (by
          have hc := nested_strip_union_exit_subset_closed H1 H2 hsub sMinus T (Or.inr hp)
          constructor
          · intro hn
            rcases hp with hp | hp
            · exact False.elim (hn (Or.inl ⟨hp.1, hc.2⟩))
            · refine ⟨hp.1, hp.2.1, hp.2.2, ?_⟩
              have hl : p.velocity 0 ≠ H2.lo := fun hl => hn (Or.inr ⟨hp.1, hp.2.1, Or.inl hl⟩)
              exact ⟨lt_of_le_of_ne hc.2.1 hl.symm, lt_of_le_of_ne hc.2.2
                (fun hh => hn (Or.inr ⟨hp.1, hp.2.1, Or.inr hh⟩))⟩
          · intro hs hn
            rcases hn with hn | hn
            · exact (ne_of_lt hs.2.1) hn.1
            · rcases hn.2.2 with hv | hv
              · exact (ne_of_gt hs.2.2.2.1) hv
              · exact (ne_of_lt hs.2.2.2.2) hv)
    have hs := μ.restrict_add_restrict_compl (measurableSet_nestedIntervalExit H2 sMinus T)
    rw [Measure.restrict_congr_set heq] at hs
    exact hs.symm
  have hsum := integral_add_measure
    (hi.restrict (s := reconstructionExit H2 sMinus T))
    (hi.restrict (s := nestedIntervalInternalExit H1 H2 sMinus T))
  have hmap : (∫ p, u p ∂μ.restrict (nestedIntervalInternalExit H1 H2 sMinus T)) =
      ∫ ep, u ep.1 ∂τ := by
    rw [← nestedIntervalRestartPoles_map]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_nestedIntervalPole H2 T)).integral_map u
  have hvalues : (∫ ep, u ep.1 ∂τ) = ∫ ep,
      ∫ p, exitProbePhysical f p ∂stripExit hlam hLam A H2 T ep ∂τ := by
    apply integral_congr_ae
    filter_upwards [(by
        have ht : ∀ᵐ p ∂(stripExit hlam hLam A H1 T e).restrict
            (nestedIntervalInternalExit H1 H2 sMinus T), sMinus < p.time := by
          filter_upwards [ae_restrict_mem
            (measurableSet_nestedIntervalInternalExit H1 H2 sMinus T)] with p hp
          exact hp.1
        rw [← nestedIntervalRestartPoles_map] at ht
        exact ((MeasurableEmbedding.subtype_coe (measurableSet_nestedIntervalPole H2 T)).ae_map_iff).mp ht)] with ep hep
    exact hrep ep hep.le
  refine hid.trans ((congrArg (fun ρ : Measure Point => ∫ p, u p ∂ρ)
    (nestedIntervalExit_boundary_split)).trans (hsum.trans (congrArg₂ (· + ·) ?_
    (hmap.trans (hvalues.trans (nested_integral_bind τ (stripExit hlam hLam A H2 T)
      (stripExit_measurable hlam hLam A H2 T) (exitProbePhysical f)
      (nestedProbe_integrable A f
        (nestedIntervalRestartExit hlam hLam A H1 H2 sMinus T e))).symm)))))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_nestedIntervalExit H2 sMinus T)] with p hp
  apply htrace
  rcases hp with hp | hp
  · exact Or.inl hp
  · exact Or.inr ⟨by linarith [hp.1], hp.2⟩

/-! # Connected smaller intervals belong to one larger disjoint component -/

/-- Every component of a nested finite union lies in a component of the larger union. -/
theorem FiniteIntervalUnion.component_contained (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) i :
    ∃ j, (H1.component i).carrier ⊆ (H2.component j).carrier :=
  by
    let I := H1.component i
    have hsub₀ := LE.le.trans (component_subset H1 i) hsub
    let v := (I.lo + I.hi) / 2
    have hv : v ∈ I.carrier := by
      dsimp [v]
      constructor <;> linarith [I.ordered]
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hsub₀ hv)
    let V := ⋃ k, ⋃ (_ : k ≠ j), (H2.component k).carrier
    have hc : I.carrier ⊆ (H2.component j).carrier ∪ V := by
      intro x hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hsub₀ hx)
      by_cases hkj : k = j
      · exact Or.inl (hkj ▸ hk)
      · exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hkj, hk⟩⟩)
    refine ⟨j, IsPreconnected.subset_left_of_subset_union isOpen_Ioo
      (isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_Ioo))) ?_ hc
      ⟨v, hv, hj⟩ isPreconnected_Ioo⟩
    apply Set.disjoint_left.mpr
    intro x hx hxV
    obtain ⟨k, hk, hxk⟩ := mem_iUnion.mp hxV |>.imp fun _ h => mem_iUnion.mp h
    exact Set.disjoint_left.mp (H2.disjoint hk.symm) hx hxk

/-! # Literal union membership and exits on a fixed component closure -/

section
variable (H : FiniteIntervalUnion) (i : Fin H.count) {v : ℝ}
  (hv : v ∈ closure (H.component i).carrier)
include hv

/-- On the closure of a component, union interior membership is precisely component membership. -/
theorem FiniteIntervalUnion.mem_carrier_on_component_closure :
    v ∈ H.carrier ↔ v ∈ (H.component i).carrier := by
  constructor
  · intro hu
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact False.elim (Set.disjoint_left.mp
        ((H.disjoint (Ne.symm hji)).closure_left (show IsOpen (H.component j).carrier
          from isOpen_Ioo)) hv hj)
  · intro hm
    exact H.component_subset i hm

/-- Union and component frontiers coincide on the closure of the chosen component. -/
theorem FiniteIntervalUnion.mem_frontier_on_component_closure :
    v ∈ frontier H.carrier ↔ v ∈ frontier (H.component i).carrier := by
  rw [frontier, H.isOpen_carrier.interior_eq, frontier,
    (show IsOpen (H.component i).carrier from isOpen_Ioo).interior_eq]
  exact ⟨fun h => ⟨hv, fun hm => h.2 (H.component_subset i hm)⟩,
    fun h => ⟨closure_mono (H.component_subset i) hv,
      fun hm => h.2 ((H.mem_carrier_on_component_closure i hv).mp hm)⟩⟩

end

/-- On a chosen closed component, the actual union exit is exactly the interval exit. -/
theorem FiniteIntervalUnion.exit_on_component_closure H
    i sMinus T p
    (hv : p.velocity 0 ∈ Icc (H.component i).lo (H.component i).hi) :
    p ∈ finiteUnionExitSet H sMinus T ↔ p ∈ reconstructionExit (H.component i) sMinus T := by
  have hcl : p.velocity 0 ∈ closure (H.component i).carrier := by
    change p.velocity 0 ∈ closure (Ioo (H.component i).lo (H.component i).hi)
    rwa [closure_Ioo (H.component i).ordered.ne]
  have hf := H.mem_frontier_on_component_closure i hcl
  have hfaces : p.velocity 0 ∈ frontier (H.component i).carrier ↔
      p.velocity 0 = (H.component i).lo ∨ p.velocity 0 = (H.component i).hi := by
    change p.velocity 0 ∈ frontier (Ioo (H.component i).lo (H.component i).hi) ↔ _
    rw [frontier_Ioo (H.component i).ordered]
    rfl
  constructor
  · rintro (hp | hp)
    · exact Or.inl ⟨hp.1, hv⟩
    · exact Or.inr ⟨hp.1, hp.2.1, hfaces.mp (hf.mp hp.2.2)⟩
  · rintro (hp | hp)
    · exact Or.inl ⟨hp.1, closure_mono (H.component_subset i) hcl⟩
    · exact Or.inr ⟨hp.1, hp.2.1, hf.mpr (hfaces.mpr hp.2.2)⟩

open Evolution

/-! # Physical finite measures determined by compact interior nonnegative tests -/

/-- Physical finite measures supported in an open set agree when all smooth interior tests agree. -/
theorem nested_physical_measure_eq {μ ν : Measure Point} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    D (hD : IsOpen D) (hμ : ∀ᵐ p ∂μ, p ∈ D) (hν : ∀ᵐ p ∂ν, p ∈ D)
    (hprobe : ∀ f, tsupport (exitProbePhysical f) ⊆ D →
      (∀ p, 0 ≤ exitProbePhysical f p) →
      (∫ p, exitProbePhysical f p ∂μ) = ∫ p, exitProbePhysical f p ∂ν) : μ = ν := by
  let e := reconstructionPhysicalHomeomorph
  let U := e ⁻¹' D
  let b := ν.map e.symm
  have hU := hD.preimage e.continuous
  have hsupport (ρ : Measure Point) (hρ : ∀ᵐ p ∂ρ, p ∈ D) :
      (ρ.map e.symm).restrict U = ρ.map e.symm := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply e.symm.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hρ] with p hp
    change _ ∈ D
    rwa [e.apply_symm_apply]
  have htest (f : EvolutionVec 1 → ℝ) hf
      hc (hs : tsupport f ⊆ U) (hn : ∀ x, 0 ≤ f x) := by
    let F : exitProbeSubmodule := ⟨f, hf, hc⟩
    have hi := hprobe F (by
      rw [exitProbePhysical, tsupport_comp_eq_preimage]
      intro p hp
      have h := hs hp
      change e (e.symm p) ∈ D at h
      simpa using h) (fun p => hn _)
    have hmap ρ : (∫ x, f x ∂ρ.map e.symm) =
        ∫ p, exitProbePhysical F p ∂ρ :=
      integral_map e.symm.continuous.measurable.aemeasurable
        hf.continuous.measurable.aestronglyMeasurable
    exact (hmap μ).trans (hi.trans (hmap ν).symm)
  have heq : (μ.map e.symm) = b := by
    apply le_antisymm
    · apply measure_le_of_smooth_integral_le hU (hsupport μ hμ)
      intro f hf hc hs hn
      exact (htest f hf hc hs hn).le
    · apply measure_le_of_smooth_integral_le hU (hsupport ν hν)
      intro f hf hc hs hn
      grind
  have hback (ρ : Measure Point) : (ρ.map e.symm).map e = ρ := by
    rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    simp
  grind

/-! # Actual larger-interval Green decomposition on all compact interior source tests -/

/-- Compact interior tests satisfy the exact Green decomposition with the true restart mixture. -/
theorem nestedIntervalGreen_probe_identity
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H1 H2
    hsub sMinus T
    e (he : sMinus < e.1.time)
    f (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H2.carrier}) :
    (∫ p, exitProbePhysical f p ∂stripGreen hlam hLam A H2 T
      (nestedPoleInclusion H1 H2 hsub T e)) =
      (∫ p, exitProbePhysical f p ∂stripGreen hlam hLam A H1 T e) +
      ∫ p, exitProbePhysical f p
        ∂nestedIntervalRestartGreen hlam hLam A H1 H2 sMinus T e := by
  let E := stripEvolution hlam hLam A H2
  let u := nestedSourcePotential H2 E T f
  let τ := nestedIntervalRestartPoles hlam hLam A H1 H2 sMinus T e
  have hid := by
    let u := nestedSourcePotential H2 (stripEvolution hlam hLam A H2) T f
    have hp := (strip_exit_probability hlam hLam A H1 sMinus T e he.le).2.1
    have heq : u =ᵐ[stripExit hlam hLam A H1 T e]
        (nestedIntervalInternalExit H1 H2 sMinus T).indicator u := by
      filter_upwards [hp] with p hp
      by_cases hm : p ∈ nestedIntervalInternalExit H1 H2 sMinus T
      · rw [indicator_of_mem hm]
      · rw [indicator_of_notMem hm]
        have hz := nestedSourcePotential_continuous_zero_exit hlam hLam A H2 (stripEvolution hlam hLam A H2) (stripEvolution_spec hlam hLam A H2) T f hfn hs
        rcases hp with hp | hp
        · exact hz.2.1 p hp.1
        · have hv := fun hv => hm ⟨hp.1, hp.2.1, hp.2.2, hv⟩
          have hc := (nested_strip_union_exit_subset_closed H1 H2 hsub sMinus T
            (Or.inr (Or.inr hp))).2
          apply hz.2.2 p
          by_cases hl : p.velocity 0 = H2.lo
          · exact Or.inl hl
          · exact Or.inr (le_antisymm hc.2 (by
              by_contra hm
              exact hv ⟨lt_of_le_of_ne hc.1 (Ne.symm hl), lt_of_not_ge hm⟩))
    have hid :
      (∫ p, exitProbePhysical f p ∂stripGreen hlam hLam A H2 T
      (nestedPoleInclusion H1 H2 hsub T e)) =
      (∫ p, exitProbePhysical f p ∂stripGreen hlam hLam A H1 T e) +
      ∫ p, nestedSourcePotential H2 (stripEvolution hlam hLam A H2) T f p
        ∂stripExit hlam hLam A H1 T e := by
      let E := stripEvolution hlam hLam A H2
      have hE := stripEvolution_spec hlam hLam A H2
      let u := nestedSourcePotential H2 E T f
      obtain ⟨⟨C, -, hC⟩, hu, hop⟩ :=
        nestedSourcePotential_regular_source hlam hLam A H2 E hE T f hfn hs
      have hi : reconstructionStrip H1 sMinus T ⊆
          {p | p.time < T ∧ p.velocity 0 ∈ H2.carrier} :=
        fun _ hp => ⟨hp.2.1, hsub hp.2.2⟩
      obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
      have hid := strip_identity_C112 hlam hLam A H1 sMinus T
        (he.trans (WithTop.coe_lt_coe.mp e.2.1)) e he u ⟨hu.1.mono hi, fun p hp => hu.2.1 p (hi hp),
          fun p hp => hu.2.2.1 p (hi hp), fun p hp => hu.2.2.2.1 p (hi hp),
          hu.2.2.2.2.1.mono hi, hu.2.2.2.2.2.1.mono hi,
          hu.2.2.2.2.2.2.1.mono hi, hu.2.2.2.2.2.2.2.mono hi⟩
        ((nestedSourcePotential_continuous_zero_exit
          hlam hLam A H2 E hE T f hfn hs).1.mono (nested_strip_union_exit_subset_closed H1 H2 hsub sMinus T)) (by
          refine ⟨max C M, fun p hp => ⟨(hC p).trans (le_max_left _ _), ?_⟩⟩
          grind)
      have hg : (forwardScalarOperator A.a u) =ᵐ[
          stripGreen hlam hLam A H1 T e] fun p => -exitProbePhysical f p := by
        filter_upwards [stripGreenOfKernel_ae_mem_stripPast H1
          (stripEvolution hlam hLam A H1).2 T e] with p hp
        exact hop p hp.1 (hsub hp.2)
      rw [integral_congr_ae hg, integral_neg] at hid
      have hr := nestedSourcePotential_eq_green A H2 E T f
        (nestedPoleInclusion H1 H2 hsub T e)
      change u e.1 = ∫ p, exitProbePhysical f p ∂stripGreen hlam hLam A H2 T
        (nestedPoleInclusion H1 H2 hsub T e) at hr
      linarith
    rw [integral_congr_ae heq,
      integral_indicator (measurableSet_nestedIntervalInternalExit H1 H2 sMinus T)] at hid
    exact hid
  have hmap : (∫ p, u p ∂(stripExit hlam hLam A H1 T e).restrict
      (nestedIntervalInternalExit H1 H2 sMinus T)) = ∫ ep, u ep.1 ∂τ := by
    rw [← nestedIntervalRestartPoles_map]
    exact integral_map measurable_subtype_coe.aemeasurable
      (nestedSourcePotential_measurable H2 E T f).aestronglyMeasurable
  have hrep : (u ·.1) =
      fun ep => ∫ p, exitProbePhysical f p ∂stripGreen hlam hLam A H2 T ep := by
    funext ep
    exact nestedSourcePotential_eq_green A H2 E T f ep
  have hb := nested_integral_bind τ (stripGreen hlam hLam A H2 T)
    (Measure.measurable_measure.mpr (stripGreen_measurable_apply hlam hLam A H2 T))
    (exitProbePhysical f)
    (nestedProbe_integrable A f
      (nestedIntervalRestartGreen hlam hLam A H1 H2 sMinus T e))
  change _ = _ + ∫ p, u p ∂(stripExit hlam hLam A H1 T e).restrict
    (nestedIntervalInternalExit H1 H2 sMinus T) at hid
  rw [hmap, hrep, ← hb] at hid
  exact hid

/-! # The exact Green measure decomposition for nested physical velocity intervals -/

/-- The actual larger Green measure is the smaller Green plus the actual internal restart Green. -/
theorem nestedIntervalGreen_identity
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H1 H2
    hsub (sMinus T : ℝ)
    e (he : sMinus < e.1.time) :
    stripGreen hlam hLam A H2 T (nestedPoleInclusion H1 H2 hsub T e) =
      stripGreen hlam hLam A H1 T e +
        nestedIntervalRestartGreen hlam hLam A H1 H2 sMinus T e := by
  let D := stripPast H2 T
  have hs ep :=
    stripGreenOfKernel_ae_mem_stripPast H2 (stripEvolution hlam hLam A H2).2 T ep
  have hsmall : ∀ᵐ p ∂stripGreen hlam hLam A H1 T e, p ∈ D := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H1
      (stripEvolution hlam hLam A H1).2 T e] with p hp
    exact ⟨hp.1, hsub hp.2⟩
  have hrestart : ∀ᵐ p ∂nestedIntervalRestartGreen hlam hLam A H1 H2 sMinus T e,
      p ∈ D := by
    rw [ae_iff]
    refine (Measure.bind_apply (m := nestedIntervalRestartPoles hlam hLam A
      H1 H2 sMinus T e) (isOpen_stripPast H2 T).measurableSet.compl
      (Measure.measurable_measure.mpr (stripGreen_measurable_apply hlam hLam A H2 T)).aemeasurable).trans ?_
    apply lintegral_eq_zero_of_ae_eq_zero
    exact Filter.Eventually.of_forall (fun ep => ae_iff.mp (hs ep))
  apply nested_physical_measure_eq D (isOpen_stripPast H2 T)
    (hs (nestedPoleInclusion H1 H2 hsub T e))
  · rw [ae_iff, Measure.add_apply, ae_iff.mp hsmall, ae_iff.mp hrestart]
    simp
  · intro f hfs hfn
    rw [integral_add_measure (nestedProbe_integrable A f _)
      (nestedProbe_integrable A f _)]
    exact nestedIntervalGreen_probe_identity hlam hLam A H1 H2 hsub
      sMinus T e he f hfn hfs

/-! # Measurable point restart poles and exact source disintegration -/

section
variable {lam Lam : ℝ}

/-- The actual internal exit of a single union pole, on the larger union pole carrier. -/
def finiteUnionPointRestartPoles (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ)
    (e : FiniteUnionPole H1 (T : WithTop ℝ)) : Measure (FiniteUnionPole H2 (T : WithTop ℝ)) :=
  ((finiteUnionExit hlam hLam A H1 T e).restrict
    (finiteUnionInternalExit H1 H2 sMinus T)).comap Subtype.val

section
variable (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- The actual point restart family is Borel, by restriction and subtype pullback. -/
theorem finiteUnionPointRestartPoles_measurable H1 H2 sMinus T :
    Measurable (finiteUnionPointRestartPoles hlam hLam A H1 H2 sMinus T) :=
      nested_measurable_family_comap _
        (nested_measurable_family_restrict _ (finiteUnionExit_measurable hlam hLam A H1 T)
          _ (measurableSet_finiteUnionInternalExit H1 H2 sMinus T)) _
            (measurableSet_finiteUnionPole H2 T)

/-- The finite-source restart is exactly the actual measurable integral of point restarts. -/
theorem finiteUnionRestartPoleMeasure_disintegration H1 H2 sMinus T
    nu :
    finiteUnionRestartPoleMeasure hlam hLam A H1 H2 sMinus T nu =
      nu.bind (finiteUnionPointRestartPoles hlam hLam A H1 H2 sMinus T) := by
  have hc := congrArg (fun μ => μ.comap
    (Subtype.val : FiniteUnionPole H2 (T : WithTop ℝ) → Point))
      (nested_bind_restrict nu (finiteUnionExit hlam hLam A H1 T)
        (finiteUnionExit_measurable hlam hLam A H1 T)
        (finiteUnionInternalExit H1 H2 sMinus T)
        (measurableSet_finiteUnionInternalExit H1 H2 sMinus T))
  exact hc.trans (nested_comap_bind nu _
    (nested_measurable_family_restrict _ (finiteUnionExit_measurable hlam hLam A H1 T)
      _ (measurableSet_finiteUnionInternalExit H1 H2 sMinus T)) _
        (measurableSet_finiteUnionPole H2 T))

end

end

/-! # Literal Green and exit decomposition for a pole in nested intervals -/

/-! # Component independence of the genuine internal-exit restart measure -/

/-- The certified component pole inclusion is measurable in the existing subtype carrier. -/
theorem measurable_componentPoleInclusion H i
    T : Measurable (componentPoleInclusion H i T) :=
  measurable_subtype_coe.subtype_mk

/-! # Actual restart mixtures are independent of certified component representations -/

/-- Restart mixture transport through a certified component inclusion.
The Green and exit consumers discharge the component-family equality by their proved APIs. -/
theorem nested_restart_bind_component
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H1 H2
    i j
    (hsub : (H1.component i).carrier ⊆ (H2.component j).carrier) (sMinus T : ℝ)
    e (he : sMinus < e.1.time)
    (k : FiniteUnionPole H2 T → Measure Point) (hk : Measurable k)
    l
    (hl : ∀ ep, k (componentPoleInclusion H2 j T ep) = l ep) :
    (finiteUnionPointRestartPoles hlam hLam A H1 H2 sMinus T
      (componentPoleInclusion H1 i T e)).bind k =
      (nestedIntervalRestartPoles hlam hLam A
        (H1.component i) (H2.component j) sMinus T e).bind l := by
  have finiteUnionPointRestartPoles_component :
    finiteUnionPointRestartPoles hlam hLam A H1 H2 sMinus T
    (componentPoleInclusion H1 i T e) =
    (nestedIntervalRestartPoles hlam hLam A
      (H1.component i) (H2.component j) sMinus T e).map (componentPoleInclusion H2 j T) := by
    apply MeasurableEmbedding.map_injective (MeasurableEmbedding.subtype_coe
      (measurableSet_finiteUnionPole H2 T))
    have hback : ((nestedIntervalRestartPoles hlam hLam A
        (H1.component i) (H2.component j) sMinus T e).map
          (componentPoleInclusion H2 j T)).map Subtype.val =
        (stripExit hlam hLam A (H1.component i) T e).restrict
          (nestedIntervalInternalExit (H1.component i) (H2.component j) sMinus T) := by
      rw [Measure.map_map measurable_subtype_coe (measurable_componentPoleInclusion H2 j T)]
      exact nestedIntervalRestartPoles_map hlam hLam A
        (H1.component i) (H2.component j) sMinus T e
    have hrestrict := by
      apply Measure.restrict_congr_set
      have hp := (strip_exit_probability hlam hLam A (H1.component i) sMinus T e he.le).2.1
      filter_upwards [hp] with p hp
      have finiteUnionInternalExit_on_component_exit :
        p ∈ finiteUnionInternalExit H1 H2 sMinus T ↔
        p ∈ nestedIntervalInternalExit (H1.component i) (H2.component j) sMinus T := by
        have hv := (nested_strip_union_exit_subset_closed (H1.component i) (H2.component j)
          hsub sMinus T (Or.inr hp)).2
        have hm := H2.mem_carrier_on_component_closure j (by
          change p.velocity 0 ∈ closure (Ioo (H2.component j).lo (H2.component j).hi)
          rwa [closure_Ioo (H2.component j).ordered.ne])
        rcases hp with hp | hp
        · constructor <;> intro hs <;> exact False.elim ((ne_of_lt hs.2.1) hp.1)
        · constructor
          · intro hs
            exact ⟨hs.1, hs.2.1, hp.2.2, hm.mp hs.2.2.2⟩
          · intro hs
            refine ⟨hs.1, hs.2.1, ?_, hm.mpr hs.2.2.2⟩
            apply H1.frontier_component_subset i
            change p.velocity 0 ∈ frontier (Ioo (H1.component i).lo (H1.component i).hi)
            rw [frontier_Ioo (H1.component i).ordered]
            exact hs.2.2.1
      exact propext finiteUnionInternalExit_on_component_exit
    exact (show (finiteUnionPointRestartPoles hlam hLam A H1 H2 sMinus T (componentPoleInclusion H1 i T e)).map Subtype.val = (finiteUnionExit hlam hLam A H1 T (componentPoleInclusion H1 i T e)).restrict (finiteUnionInternalExit H1 H2 sMinus T) from by
        refine (map_comap_subtype_coe (measurableSet_finiteUnionPole H2 T) _).trans ?_
        apply Measure.restrict_eq_self_of_ae_mem
        filter_upwards [ae_restrict_mem
          (measurableSet_finiteUnionInternalExit H1 H2 sMinus T)] with p hp
        exact ⟨WithTop.coe_lt_coe.mpr hp.2.1, hp.2.2.2⟩).trans
        ((congrArg (fun μ => μ.restrict
          (finiteUnionInternalExit H1 H2 sMinus T)) (finiteUnionExit_component hlam hLam A H1 i T e)).trans (hrestrict.trans hback.symm))
  exact (congrArg (·.bind k) finiteUnionPointRestartPoles_component).trans ((nested_bind_map _ _ (measurable_componentPoleInclusion H2 j T) k hk).trans
    (Measure.bind_congr_right (Filter.Eventually.of_forall hl)))

/-! # The literal nested Green and exit identities at a finite-union starting pole -/

/-- The literal nested identities hold for every physical pole of a finite interval union. -/
theorem strip_nested_union_point
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H1 H2
    hsub (sMinus T : ℝ)
    e (he : sMinus < e.1.time) :
    finiteUnionGreen hlam hLam A H2 T
      (finiteUnionNestedPoleInclusion H1 H2 hsub T e) =
      finiteUnionGreen hlam hLam A H1 T e +
        (finiteUnionPointRestartPoles hlam hLam A H1 H2 sMinus T e).bind
          (finiteUnionGreen hlam hLam A H2 T) ∧
    finiteUnionExit hlam hLam A H2 T
      (finiteUnionNestedPoleInclusion H1 H2 hsub T e) =
      (finiteUnionExit hlam hLam A H1 T e).restrict (finiteUnionExitSet H2 sMinus T) +
        (finiteUnionPointRestartPoles hlam hLam A H1 H2 sMinus T e).bind
          (finiteUnionExit hlam hLam A H2 T) := by
  let i := finiteUnionPoleIndex H1 T e
  let ep := finiteUnionComponentPole H1 T e
  obtain ⟨j, hij⟩ := H1.component_contained H2 hsub i
  have hh :
    let ep := componentPoleInclusion H1 i T ep
    let eb := finiteUnionNestedPoleInclusion H1 H2 hsub T ep
    let τ := finiteUnionPointRestartPoles hlam hLam A H1 H2 sMinus T ep
    finiteUnionGreen hlam hLam A H2 T eb =
      finiteUnionGreen hlam hLam A H1 T ep +
        τ.bind (finiteUnionGreen hlam hLam A H2 T) ∧
    finiteUnionExit hlam hLam A H2 T eb =
      (finiteUnionExit hlam hLam A H1 T ep).restrict
        (finiteUnionExitSet H2 sMinus T) + τ.bind (finiteUnionExit hlam hLam A H2 T) := by
    let e2 := nestedPoleInclusion (H1.component i) (H2.component j) hij T ep
    have hp :
      finiteUnionNestedPoleInclusion H1 H2 hsub T (componentPoleInclusion H1 i T ep) =
      componentPoleInclusion H2 j T
        (nestedPoleInclusion (H1.component i) (H2.component j) hij T ep) :=
      rfl
    have hGb := (congrArg (finiteUnionGreen hlam hLam A H2 T) hp).trans
      (finiteUnionGreen_component hlam hLam A H2 j T e2)
    have hOb := (congrArg (finiteUnionExit hlam hLam A H2 T) hp).trans
      (finiteUnionExit_component hlam hLam A H2 j T e2)
    have hGτ := nested_restart_bind_component hlam hLam A H1 H2 i j hij sMinus T ep he
      (finiteUnionGreen hlam hLam A H2 T)
      (finiteUnionGreen_measurable hlam hLam A H2 T)
      (stripGreen hlam hLam A (H2.component j) T)
      (finiteUnionGreen_component hlam hLam A H2 j T)
    have hOτ := nested_restart_bind_component hlam hLam A H1 H2 i j hij sMinus T ep he
      (finiteUnionExit hlam hLam A H2 T)
      (finiteUnionExit_measurable hlam hLam A H2 T)
      (stripExit hlam hLam A (H2.component j) T)
      (finiteUnionExit_component hlam hLam A H2 j T)
    have houter := (congrArg (·.restrict (finiteUnionExitSet H2 sMinus T)) (finiteUnionExit_component hlam hLam A H1 i T ep)).trans
        (by
          apply Measure.restrict_congr_set
          filter_upwards [nested_exit_ae_larger_slab hlam hLam A
            (H1.component i) (H2.component j) hij sMinus T ep he.le] with p hp
          exact propext (H2.exit_on_component_closure j sMinus T p hp.2.2))
    constructor
    · exact hGb.trans ((nestedIntervalGreen_identity hlam hLam A
        (H1.component i) (H2.component j) hij sMinus T ep he).trans
          (congrArg₂ (· + ·) (finiteUnionGreen_component hlam hLam A H1 i T ep).symm hGτ.symm))
    · exact hOb.trans ((show stripExit hlam hLam A (H2.component j) T (nestedPoleInclusion (H1.component i) (H2.component j) hij T ep) = (stripExit hlam hLam A (H1.component i) T ep).restrict (reconstructionExit (H2.component j) sMinus T) + nestedIntervalRestartExit hlam hLam A (H1.component i) (H2.component j) sMinus T ep from by
          apply nested_physical_measure_eq univ isOpen_univ
            (Filter.Eventually.of_forall (fun _ => mem_univ _))
            (Filter.Eventually.of_forall (fun _ => mem_univ _))
          intro f _ _
          rw [integral_add_measure (nestedProbe_integrable A f _)
            (nestedProbe_integrable A f _)]
          exact nestedIntervalExit_probe_identity hlam hLam A (H1.component i) (H2.component j) hij sMinus T ep he f).trans
          (congrArg₂ (· + ·) houter.symm hOτ.symm))
  dsimp only at hh
  exact hh

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
