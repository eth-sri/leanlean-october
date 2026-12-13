module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRestart
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.GreenTestExtensionSpatialTail
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripIntervalBoundary
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripSourceIdentity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRepresentation
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open HypoellipticAleksandrov MeasureTheory Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

section
variable (H : FiniteIntervalUnion) (i : Fin H.count) {v : ℝ} (hv : v ∈ closure (H.component i).carrier)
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
        ((H.disjoint (Ne.symm hji)).closure_left (isOpen_Ioo)) hv hj)
  · intro hm
    exact H.component_subset i hm

/-- Union and component frontiers coincide on the closure of the chosen component. -/
theorem FiniteIntervalUnion.mem_frontier_on_component_closure :
    v ∈ frontier H.carrier ↔ v ∈ frontier (H.component i).carrier := by
  rw [frontier, H.isOpen_carrier.interior_eq, frontier,
    (show IsOpen (H.component i).carrier from isOpen_Ioo).interior_eq]
  simp only [mem_sdiff]
  exact ⟨fun h => ⟨hv, fun hm => h.2 (H.component_subset i hm)⟩,
    fun h => ⟨closure_mono (H.component_subset i) hv,
      fun hm => h.2 ((H.mem_carrier_on_component_closure i hv).mp hm)⟩⟩

end

/-- On a chosen closed component, the actual union exit is exactly the interval exit. -/
theorem FiniteIntervalUnion.exit_on_component_closure (H : FiniteIntervalUnion)
    (i : Fin H.count) (sMinus T : ℝ) (p : Point)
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
    simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (hp | hp)
    · exact Or.inl ⟨hp.1, hv⟩
    · exact Or.inr ⟨hp.1, hp.2.1, hfaces.mp (hf.mp hp.2.2)⟩
  · rintro (hp | hp)
    · exact Or.inl ⟨hp.1, closure_mono (H.component_subset i) hcl⟩
    · exact Or.inr ⟨hp.1, hp.2.1, hf.mpr (hfaces.mpr hp.2.2)⟩

/-- At a smaller component exit, the union internal boundary is the same interval internal face. -/
theorem finiteUnionInternalExit_on_component_exit
    (H1 H2 : FiniteIntervalUnion) (i : Fin H1.count) (j : Fin H2.count)
    (hsub : (H1.component i).carrier ⊆ (H2.component j).carrier)
    (sMinus T : ℝ) (p : Point)
    (hp : p ∈ reconstructionExit (H1.component i) sMinus T) :
    p ∈ finiteUnionInternalExit H1 H2 sMinus T ↔
      p ∈ nestedIntervalInternalExit (H1.component i) (H2.component j) sMinus T := by
  have hv := (nested_strip_union_exit_subset_closed (H1.component i) (H2.component j)
    hsub sMinus T (Or.inr hp)).2
  have hcl : p.velocity 0 ∈ closure (H2.component j).carrier := by
    change p.velocity 0 ∈ closure (Ioo (H2.component j).lo (H2.component j).hi)
    rwa [closure_Ioo (H2.component j).ordered.ne]
  have hm := H2.mem_carrier_on_component_closure j hcl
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
      simpa only [mem_insert_iff, mem_singleton_iff] using hs.2.2.1

/-- The actual larger exit mixture restarted from the smaller internal boundary. -/
def nestedIntervalRestartExit
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) : Measure Point :=
  (nestedIntervalRestartPoles hH hLE hlam hLam A H1 H2 sMinus T e).bind
    (stripExit hH hLE hlam hLam A H2 T)

/-- The actual restarted exit mixture is finite. -/
instance nestedIntervalRestartExit_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) :
    IsFiniteMeasure (nestedIntervalRestartExit hH hLE hlam hLam A H1 H2 sMinus T e) := by
  constructor
  unfold nestedIntervalRestartExit
  rw [Measure.bind_apply MeasurableSet.univ
    (stripExit_measurable hH hLE hlam hLam A H2 T).aemeasurable]
  simp only [stripExit_mass_one, lintegral_const, one_mul]
  exact measure_lt_top _ _

section
variable (H1 H2 : Interval) (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ) (e : StripPole H1 (T : WithTop ℝ)) (he : sMinus < e.1.time)
include he

/-- Every compact probe satisfies the literal larger-exit equals outer-exit plus restart
  identity. -/
theorem nestedIntervalExit_probe_identity
    (f : exitProbeSubmodule) :
    (∫ p, exitProbePhysical f p ∂stripExit hH hLE hlam hLam A H2 T
      (nestedPoleInclusion H1 H2 hsub T e)) =
      (∫ p, exitProbePhysical f p ∂(stripExit hH hLE hlam hLam A H1 T e).restrict
        (reconstructionExit H2 sMinus T)) +
      ∫ p, exitProbePhysical f p
        ∂nestedIntervalRestartExit hH hLE hlam hLam A H1 H2 sMinus T e := by
  obtain ⟨u, hc, hb, htrace, hrep, hid⟩ := exists_nested_exit_potential
    hH hLE hlam hLam A H1 H2 hsub sMinus T e he f
  let μ := stripExit hH hLE hlam hLam A H1 T e
  let τ := nestedIntervalRestartPoles hH hLE hlam hLam A H1 H2 sMinus T e
  have hi := nestedSlab_integrable H2 sMinus T μ u
    (nested_exit_ae_larger_slab hH hLE hlam hLam A H1 H2 hsub sMinus T e he.le) hc hb
  have hsplit := congrArg (fun ρ : Measure Point => ∫ p, u p ∂ρ)
    (nestedIntervalExit_boundary_split hH hLE hlam hLam A H1 H2 hsub sMinus T e he)
  have hsum := integral_add_measure
    (hi.restrict (s := reconstructionExit H2 sMinus T))
    (hi.restrict (s := nestedIntervalInternalExit H1 H2 sMinus T))
  have houter : (∫ p, u p ∂μ.restrict (reconstructionExit H2 sMinus T)) =
      ∫ p, exitProbePhysical f p ∂μ.restrict (reconstructionExit H2 sMinus T) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_nestedIntervalExit H2 sMinus T)] with p hp
    apply htrace
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr ⟨by linarith [hp.1], hp.2⟩
  have hmap : (∫ p, u p ∂μ.restrict (nestedIntervalInternalExit H1 H2 sMinus T)) =
      ∫ ep, u ep.1 ∂τ := by
    rw [← nestedIntervalRestartPoles_map hH hLE hlam hLam A H1 H2 sMinus T e]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_nestedIntervalPole H2 T)).integral_map u
  have hvalues : (∫ ep, u ep.1 ∂τ) = ∫ ep,
      ∫ p, exitProbePhysical f p ∂stripExit hH hLE hlam hLam A H2 T ep ∂τ := by
    apply integral_congr_ae
    filter_upwards [nestedIntervalRestartPoles_ae_time_gt
      hH hLE hlam hLam A H1 H2 sMinus T e] with ep hep
    exact hrep ep hep.le
  have hbind := nested_integral_bind τ (stripExit hH hLE hlam hLam A H2 T)
    (stripExit_measurable hH hLE hlam hLam A H2 T) (exitProbePhysical f)
    (nestedProbe_integrable A f
      (nestedIntervalRestartExit hH hLE hlam hLam A H1 H2 sMinus T e))
  exact hid.trans (hsplit.trans (hsum.trans (congrArg₂ (· + ·) houter
    (hmap.trans (hvalues.trans hbind.symm)))))

/-- The actual larger exit measure is the smaller outer exit plus its actual internal restart. -/
theorem nestedIntervalExit_identity :
    stripExit hH hLE hlam hLam A H2 T (nestedPoleInclusion H1 H2 hsub T e) =
      (stripExit hH hLE hlam hLam A H1 T e).restrict (reconstructionExit H2 sMinus T) +
        nestedIntervalRestartExit hH hLE hlam hLam A H1 H2 sMinus T e := by
  apply nested_physical_measure_eq univ isOpen_univ
    (Filter.Eventually.of_forall (fun _ => mem_univ _))
    (Filter.Eventually.of_forall (fun _ => mem_univ _))
  intro f _ _
  rw [integral_add_measure (nestedProbe_integrable A f _)
    (nestedProbe_integrable A f _)]
  exact nestedIntervalExit_probe_identity hH hLE hlam hLam A H1 H2 hsub sMinus T e he f

end

/-- The actual internal exit of a single union pole, on the larger union pole carrier. -/
def finiteUnionPointRestartPoles
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ)
    (e : FiniteUnionPole H1 (T : WithTop ℝ)) : Measure (FiniteUnionPole H2 (T : WithTop ℝ)) :=
  ((finiteUnionExit hH hLE hlam hLam A H1 T e).restrict
    (finiteUnionInternalExit H1 H2 sMinus T)).comap Subtype.val

/-- Single-pole internal exits are finite. -/
instance finiteUnionPointRestartPoles_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ)
    (e : FiniteUnionPole H1 (T : WithTop ℝ)) :
    IsFiniteMeasure (finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 sMinus T e) := by
  unfold finiteUnionPointRestartPoles
  infer_instance

section
variable (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ)

/-- The actual point restart family is Borel, by restriction and subtype pullback. -/
theorem finiteUnionPointRestartPoles_measurable :
    Measurable (finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 sMinus T) := by
  exact nested_measurable_family_comap _
    (nested_measurable_family_restrict _ (finiteUnionExit_measurable hH hLE hlam hLam A H1 T)
      _ (measurableSet_finiteUnionInternalExit H1 H2 sMinus T)) _
        (measurableSet_finiteUnionPole H2 T)

/-- The finite-source restart is exactly the actual measurable integral of point restarts. -/
theorem finiteUnionRestartPoleMeasure_disintegration
    (nu : Measure (FiniteUnionPole H1 (T : WithTop ℝ))) :
    finiteUnionRestartPoleMeasure hH hLE hlam hLam A H1 H2 sMinus T nu =
      nu.bind (finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 sMinus T) := by
  unfold finiteUnionRestartPoleMeasure finiteUnionRestartMeasure finiteUnionExitMixture
  have hr := nested_bind_restrict nu (finiteUnionExit hH hLE hlam hLam A H1 T)
    (finiteUnionExit_measurable hH hLE hlam hLam A H1 T)
    (finiteUnionInternalExit H1 H2 sMinus T)
    (measurableSet_finiteUnionInternalExit H1 H2 sMinus T)
  have hc := congrArg (fun μ : Measure Point => μ.comap
    (Subtype.val : FiniteUnionPole H2 (T : WithTop ℝ) → Point)) hr
  exact hc.trans (nested_comap_bind nu _
    (nested_measurable_family_restrict _ (finiteUnionExit_measurable hH hLE hlam hLam A H1 T)
      _ (measurableSet_finiteUnionInternalExit H1 H2 sMinus T)) _
        (measurableSet_finiteUnionPole H2 T))

/-- Returning point restart poles to physical coordinates recovers the literal restricted exit. -/
theorem finiteUnionPointRestartPoles_map
    (e : FiniteUnionPole H1 (T : WithTop ℝ)) :
    (finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 sMinus T e).map Subtype.val =
      (finiteUnionExit hH hLE hlam hLam A H1 T e).restrict
        (finiteUnionInternalExit H1 H2 sMinus T) := by
  unfold finiteUnionPointRestartPoles
  refine (map_comap_subtype_coe (measurableSet_finiteUnionPole H2 T) _).trans ?_
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [ae_restrict_mem
    (measurableSet_finiteUnionInternalExit H1 H2 sMinus T)] with p hp
  exact ⟨WithTop.coe_lt_coe.mpr hp.2.1, hp.2.2.2⟩

end

/-- The certified component pole inclusion is measurable in the existing subtype carrier. -/
theorem measurable_componentPoleInclusion (H : FiniteIntervalUnion) (i : Fin H.count)
    (T : WithTop ℝ) : Measurable (componentPoleInclusion H i T) :=
  measurable_subtype_coe.subtype_mk

section
variable (H1 H2 : FiniteIntervalUnion) (i : Fin H1.count) (j : Fin H2.count) (hsub : (H1.component i).carrier ⊆ (H2.component j).carrier) (sMinus T : ℝ) (e : StripPole (H1.component i) (T : WithTop ℝ)) (he : sMinus < e.1.time)
include hsub he

/-- The actual union restart on a component is the image of that component's actual restart. -/
theorem finiteUnionPointRestartPoles_component :
    finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 sMinus T
      (componentPoleInclusion H1 i T e) =
      (nestedIntervalRestartPoles hH hLE hlam hLam A
        (H1.component i) (H2.component j) sMinus T e).map (componentPoleInclusion H2 j T) := by
  apply MeasurableEmbedding.map_injective (MeasurableEmbedding.subtype_coe
    (measurableSet_finiteUnionPole H2 T))
  have hback : ((nestedIntervalRestartPoles hH hLE hlam hLam A
      (H1.component i) (H2.component j) sMinus T e).map
        (componentPoleInclusion H2 j T)).map Subtype.val =
      (stripExit hH hLE hlam hLam A (H1.component i) T e).restrict
        (nestedIntervalInternalExit (H1.component i) (H2.component j) sMinus T) := by
    rw [Measure.map_map measurable_subtype_coe (measurable_componentPoleInclusion H2 j T)]
    exact nestedIntervalRestartPoles_map hH hLE hlam hLam A
      (H1.component i) (H2.component j) sMinus T e
  have hΩ := finiteUnionExit_component hH hLE hlam hLam A H1 i T e
  have hrestrict : (stripExit hH hLE hlam hLam A (H1.component i) T e).restrict
      (finiteUnionInternalExit H1 H2 sMinus T) =
      (stripExit hH hLE hlam hLam A (H1.component i) T e).restrict
        (nestedIntervalInternalExit (H1.component i) (H2.component j) sMinus T) := by
    apply Measure.restrict_congr_set
    have hp : ∀ᵐ p ∂stripExit hH hLE hlam hLam A (H1.component i) T e,
        p ∈ reconstructionExit (H1.component i) sMinus T := by
      rw [ae_iff]
      exact (strip_exit_probability hH hLE hlam hLam A (H1.component i) sMinus T e he.le).2.1
    filter_upwards [hp] with p hp
    exact propext (finiteUnionInternalExit_on_component_exit H1 H2 i j hsub sMinus T p hp)
  exact (finiteUnionPointRestartPoles_map hH hLE hlam hLam A H1 H2 sMinus T
    (componentPoleInclusion H1 i T e)).trans
      ((congrArg (fun μ : Measure Point => μ.restrict
        (finiteUnionInternalExit H1 H2 sMinus T)) hΩ).trans (hrestrict.trans hback.symm))

/-- Restart mixture transport through a certified component inclusion.
The Green and exit consumers discharge the component-family equality by their proved APIs. -/
theorem nested_restart_bind_component
    (k : FiniteUnionPole H2 (T : WithTop ℝ) → Measure Point) (hk : Measurable k)
    (l : StripPole (H2.component j) (T : WithTop ℝ) → Measure Point)
    (hl : ∀ ep, k (componentPoleInclusion H2 j T ep) = l ep) :
    (finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 sMinus T
      (componentPoleInclusion H1 i T e)).bind k =
      (nestedIntervalRestartPoles hH hLE hlam hLam A
        (H1.component i) (H2.component j) sMinus T e).bind l := by
  have hr := finiteUnionPointRestartPoles_component
    hH hLE hlam hLam A H1 H2 i j hsub sMinus T e he
  have h := congrArg (fun μ => μ.bind k) hr
  exact h.trans ((nested_bind_map _ _ (measurable_componentPoleInclusion H2 j T) k hk).trans
    (Measure.bind_congr_right (Filter.Eventually.of_forall hl)))

end

/-- A nested union inclusion and certified component inclusion are the same physical pole. -/
theorem finiteUnionNestedPoleInclusion_component
    (H1 H2 : FiniteIntervalUnion) (hsub : H1.carrier ⊆ H2.carrier)
    (i : Fin H1.count) (j : Fin H2.count)
    (hij : (H1.component i).carrier ⊆ (H2.component j).carrier) (T : WithTop ℝ)
    (e : StripPole (H1.component i) T) :
    finiteUnionNestedPoleInclusion H1 H2 hsub T (componentPoleInclusion H1 i T e) =
      componentPoleInclusion H2 j T
        (nestedPoleInclusion (H1.component i) (H2.component j) hij T e) := by
  apply Subtype.ext
  rfl

/-- The larger union and larger component exits give identical restrictions of a smaller exit. -/
theorem nested_component_outer_restriction (H1 H2 : FiniteIntervalUnion)
    (i : Fin H1.count) (j : Fin H2.count)
    (hsub : (H1.component i).carrier ⊆ (H2.component j).carrier) (sMinus T : ℝ)
    (e : StripPole (H1.component i) (T : WithTop ℝ)) (he : sMinus < e.1.time) :
    (stripExit hH hLE hlam hLam A (H1.component i) T e).restrict
      (finiteUnionExitSet H2 sMinus T) =
      (stripExit hH hLE hlam hLam A (H1.component i) T e).restrict
        (reconstructionExit (H2.component j) sMinus T) := by
  apply Measure.restrict_congr_set
  filter_upwards [nested_exit_ae_larger_slab hH hLE hlam hLam A
    (H1.component i) (H2.component j) hsub sMinus T e he.le] with p hp
  exact propext (H2.exit_on_component_closure j sMinus T p hp.2.2)

/-- Both actual union measure identities hold on every certified nested component. -/
theorem nested_union_component_identity
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) (i : Fin H1.count) (j : Fin H2.count)
    (hij : (H1.component i).carrier ⊆ (H2.component j).carrier) (sMinus T : ℝ)
    (e : StripPole (H1.component i) (T : WithTop ℝ)) (he : sMinus < e.1.time) :
    let ep := componentPoleInclusion H1 i T e
    let eb := finiteUnionNestedPoleInclusion H1 H2 hsub T ep
    let τ := finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 sMinus T ep
    finiteUnionGreen hH hLE hlam hLam A H2 T eb =
      finiteUnionGreen hH hLE hlam hLam A H1 T ep +
        τ.bind (finiteUnionGreen hH hLE hlam hLam A H2 T) ∧
    finiteUnionExit hH hLE hlam hLam A H2 T eb =
      (finiteUnionExit hH hLE hlam hLam A H1 T ep).restrict
        (finiteUnionExitSet H2 sMinus T) + τ.bind (finiteUnionExit hH hLE hlam hLam A H2 T) := by
  dsimp only
  let e2 := nestedPoleInclusion (H1.component i) (H2.component j) hij T e
  have hp := finiteUnionNestedPoleInclusion_component H1 H2 hsub i j hij T e
  have hGb := (congrArg (finiteUnionGreen hH hLE hlam hLam A H2 T) hp).trans
    (finiteUnionGreen_component hH hLE hlam hLam A H2 j T e2)
  have hOb := (congrArg (finiteUnionExit hH hLE hlam hLam A H2 T) hp).trans
    (finiteUnionExit_component hH hLE hlam hLam A H2 j T e2)
  have hGs := finiteUnionGreen_component hH hLE hlam hLam A H1 i T e
  have hOs := finiteUnionExit_component hH hLE hlam hLam A H1 i T e
  have hGτ := nested_restart_bind_component hH hLE hlam hLam A H1 H2 i j hij sMinus T e he
    (finiteUnionGreen hH hLE hlam hLam A H2 T)
    (finiteUnionGreen_measurable hH hLE hlam hLam A H2 T)
    (stripGreen hH hLE hlam hLam A (H2.component j) T)
    (fun ep => finiteUnionGreen_component hH hLE hlam hLam A H2 j T ep)
  have hOτ := nested_restart_bind_component hH hLE hlam hLam A H1 H2 i j hij sMinus T e he
    (finiteUnionExit hH hLE hlam hLam A H2 T)
    (finiteUnionExit_measurable hH hLE hlam hLam A H2 T)
    (stripExit hH hLE hlam hLam A (H2.component j) T)
    (fun ep => finiteUnionExit_component hH hLE hlam hLam A H2 j T ep)
  have houter := (congrArg (fun μ : Measure Point =>
    μ.restrict (finiteUnionExitSet H2 sMinus T)) hOs).trans
      (nested_component_outer_restriction hH hLE hlam hLam A H1 H2 i j hij sMinus T e he)
  constructor
  · exact hGb.trans ((nestedIntervalGreen_identity hH hLE hlam hLam A
      (H1.component i) (H2.component j) hij sMinus T e he).trans
        (congrArg₂ (· + ·) hGs.symm hGτ.symm))
  · exact hOb.trans ((nestedIntervalExit_identity hH hLE hlam hLam A
      (H1.component i) (H2.component j) hij sMinus T e he).trans
        (congrArg₂ (· + ·) houter.symm hOτ.symm))

section
variable (H1 H2 : FiniteIntervalUnion)

/-- The literal nested identities hold for every physical pole of a finite interval union. -/
theorem strip_nested_union_point
    (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ)
    (e : FiniteUnionPole H1 (T : WithTop ℝ)) (he : sMinus < e.1.time) :
    finiteUnionGreen hH hLE hlam hLam A H2 T
      (finiteUnionNestedPoleInclusion H1 H2 hsub T e) =
      finiteUnionGreen hH hLE hlam hLam A H1 T e +
        (finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 sMinus T e).bind
          (finiteUnionGreen hH hLE hlam hLam A H2 T) ∧
    finiteUnionExit hH hLE hlam hLam A H2 T
      (finiteUnionNestedPoleInclusion H1 H2 hsub T e) =
      (finiteUnionExit hH hLE hlam hLam A H1 T e).restrict (finiteUnionExitSet H2 sMinus T) +
        (finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 sMinus T e).bind
          (finiteUnionExit hH hLE hlam hLam A H2 T) := by
  let i := finiteUnionPoleIndex H1 T e
  let ep := finiteUnionComponentPole H1 T e
  obtain ⟨j, hij⟩ := H1.component_contained H2 hsub i
  have hh := nested_union_component_identity hH hLE hlam hLam A H1 H2 hsub i j hij
    sMinus T ep he
  have heq : componentPoleInclusion H1 i T ep = e := by apply Subtype.ext; rfl
  dsimp only at hh
  rw [heq] at hh
  exact hh

/-- On the prescribed exit, lowering its time origin does not change an internal face. -/
theorem enlarged_internal_restrict_eq (s T : ℝ)
    (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ finiteUnionExitSet H1 s T) :
    mu.restrict (finiteUnionInternalExit H1 H2 (s - 1) T) =
      mu.restrict (finiteUnionInternalExit H1 H2 s T) := by
  apply Measure.restrict_congr_set
  filter_upwards [hmu] with p hp
  apply propext
  change (s - 1 < p.time ∧ p.time < T ∧
      p.velocity 0 ∈ frontier H1.carrier ∩ H2.carrier) ↔
    (s < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier H1.carrier ∩ H2.carrier)
  rcases hp with hp | hp
  · rw [hp.1]
    simp
  · constructor
    · intro h
      exact ⟨hp.1, h.2⟩
    · intro h
      exact ⟨by linarith [h.1], h.2⟩

/-- On a smaller prescribed exit, lowering time does not change the larger outer face. -/
theorem enlarged_outer_restrict_eq (s T : ℝ)
    (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ finiteUnionExitSet H1 s T) :
    mu.restrict (finiteUnionExitSet H2 (s - 1) T) =
      mu.restrict (finiteUnionExitSet H2 s T) := by
  apply Measure.restrict_congr_set
  filter_upwards [hmu] with p hp
  apply propext
  change (p.time = T ∧ p.velocity 0 ∈ closure H2.carrier ∨
      s - 1 < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier H2.carrier) ↔
    (p.time = T ∧ p.velocity 0 ∈ closure H2.carrier ∨
      s < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier H2.carrier)
  rcases hp with hp | hp
  · rw [hp.1]
    simp
  · constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨hp.1, h.2⟩
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨by linarith [h.1], h.2⟩

/-- The literal nested union decomposition is valid also at the lower time endpoint. -/
theorem enlarged_nested_union_point
    (hsub : H1.carrier ⊆ H2.carrier) (s T : ℝ)
    (e : FiniteUnionPole H1 (T : WithTop ℝ)) (he : s ≤ e.1.time) :
    finiteUnionGreen hH hLE hlam hLam A H2 T
      (finiteUnionNestedPoleInclusion H1 H2 hsub T e) =
      finiteUnionGreen hH hLE hlam hLam A H1 T e +
        (finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 s T e).bind
          (finiteUnionGreen hH hLE hlam hLam A H2 T) ∧
    finiteUnionExit hH hLE hlam hLam A H2 T
      (finiteUnionNestedPoleInclusion H1 H2 hsub T e) =
      (finiteUnionExit hH hLE hlam hLam A H1 T e).restrict (finiteUnionExitSet H2 s T) +
        (finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 s T e).bind
          (finiteUnionExit hH hLE hlam hLam A H2 T) := by
  have hs : s - 1 < e.1.time := by linarith
  have hm : ∀ᵐ p ∂finiteUnionExit hH hLE hlam hLam A H1 T e,
      p ∈ finiteUnionExitSet H1 s T := by
    rw [ae_iff]
    exact finiteUnionExit_compl_exit hH hLE hlam hLam A H1 s T e he
  have h := strip_nested_union_point hH hLE hlam hLam A H1 H2 hsub (s - 1) T e hs
  have hi : finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 (s - 1) T e =
      finiteUnionPointRestartPoles hH hLE hlam hLam A H1 H2 s T e := by
    unfold finiteUnionPointRestartPoles
    rw [enlarged_internal_restrict_eq H1 H2 s T _ hm]
  rw [hi, enlarged_outer_restrict_eq H1 H2 s T _ hm] at h
  exact h

end

/-- The genuine nested-strip identities for a finite measure supported in the smaller open strip.
The source's lower-time endpoint is retained in the supported source measure. -/
theorem enlarged_strip_nested
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ) (_hT : sMinus < T)
    (nu : Measure (FiniteUnionPole H1 (T : WithTop ℝ))) [IsFiniteMeasure nu]
    (hnu : ∀ᵐ e ∂nu, sMinus ≤ e.1.time) :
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
    exact enlarged_nested_union_point hH hLE hlam hLam A H1 H2 hsub sMinus T e he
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

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
