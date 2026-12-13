module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.GreenTestExtensionCanonical
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripKernelIntegral
import Mathlib.Topology.Connected.Basic

/-! # Finite disjoint velocity interval unions and their unique component poles -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov

/-- A finite disjoint union is represented by its actual open interval components. -/
structure FiniteIntervalUnion where
  count : ℕ
  component : Fin count → Interval
  disjoint : Pairwise (fun i j => Disjoint (component i).carrier (component j).carrier)

/-- The physical velocity carrier of the finite union. -/
def FiniteIntervalUnion.carrier (H : FiniteIntervalUnion) : Set ℝ :=
  ⋃ i, (H.component i).carrier

section
variable (H : FiniteIntervalUnion)

/-- Every component is contained in the velocity union. -/
theorem FiniteIntervalUnion.component_subset i :
    (H.component i).carrier ⊆ H.carrier := subset_iUnion (fun j => (H.component j).carrier) i

/-- The union is open in the physical scalar velocity coordinate. -/
theorem FiniteIntervalUnion.isOpen_carrier : IsOpen H.carrier :=
  isOpen_iUnion (fun _ => isOpen_Ioo)

/-- A velocity in the union belongs to exactly one component. -/
theorem FiniteIntervalUnion.existsUnique_component
    {v} (hv : v ∈ H.carrier) : ∃! i, v ∈ (H.component i).carrier := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hv
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  exact Set.disjoint_left.mp (H.disjoint hji) hj hi

/-- The selected component is chosen from proved unique geometric membership. -/
def FiniteIntervalUnion.componentIndex
    (v : ℝ) (hv : v ∈ H.carrier) : Fin H.count :=
  (H.existsUnique_component hv).exists.choose

/-- The selected component contains the given physical velocity. -/
theorem FiniteIntervalUnion.mem_componentIndex
    v hv : v ∈ (H.component (H.componentIndex v hv)).carrier :=
  (H.existsUnique_component hv).exists.choose_spec

/-- Any certified component gives the same selected index; there is no choice dependence. -/
theorem FiniteIntervalUnion.componentIndex_eq
    {v} hv i (hi : v ∈ (H.component i).carrier) :
    H.componentIndex v hv = i := by
  obtain ⟨j, hj, hu⟩ := H.existsUnique_component hv
  exact (hu _ (H.mem_componentIndex v hv)).trans (hu i hi).symm

end

/-- A physical pole for a finite disjoint union retains the same time convention. -/
abbrev FiniteUnionPole (H : FiniteIntervalUnion) (T : WithTop ℝ) :=
  {p : Point // (p.time : WithTop ℝ) < T ∧ p.velocity 0 ∈ H.carrier}

section
variable (H : FiniteIntervalUnion)

section
variable (T : WithTop ℝ)

/-- The component selected by a physical union pole. -/
def finiteUnionPoleIndex
    (e : FiniteUnionPole H T) : Fin H.count := H.componentIndex (e.1.velocity 0) e.2.2

/-- Regard a union pole as a pole in its unique interval component. -/
def finiteUnionComponentPole
    (e : FiniteUnionPole H T) : StripPole (H.component (finiteUnionPoleIndex H T e)) T :=
  ⟨e.1, e.2.1, H.mem_componentIndex _ e.2.2⟩

end

/-- Include a certified component pole into the union without changing physical coordinates. -/
def componentPoleInclusion (i : Fin H.count)
    (T : WithTop ℝ) (e : StripPole (H.component i) T) : FiniteUnionPole H T :=
  ⟨e.1, e.2.1, H.component_subset i e.2.2⟩

/-- Component inclusion followed by selection recovers the original component. -/
theorem finiteUnionPoleIndex_inclusion i
    T e :
    finiteUnionPoleIndex H T (componentPoleInclusion H i T e) = i :=
  H.componentIndex_eq _ i e.2.2

end

/-- A single interval is a finite union with one component. -/
def Interval.toFiniteUnion (H : Interval) : FiniteIntervalUnion where
  count := 1
  component := fun _ => H
  disjoint := fun _i _j h => False.elim (h (Subsingleton.elim _ _))

/-- The singleton representation has exactly the original scalar carrier. -/
theorem Interval.toFiniteUnion_carrier (H : Interval) : H.toFiniteUnion.carrier = H.carrier := by
  ext v
  simp only [FiniteIntervalUnion.carrier, Interval.toFiniteUnion, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact hi
  · intro hv
    exact ⟨0, hv⟩

/-! # Componentwise physical Green and exit measures on finite disjoint interval unions -/

section
variable {lam Lam : ℝ}

/-- The union Green measure is the actual Green measure of the pole's unique component. -/
def finiteUnionGreen (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : WithTop ℝ)
    (e : FiniteUnionPole H T) : Measure Point :=
  stripGreen hlam hLam A (H.component (finiteUnionPoleIndex H T e)) T
    (finiteUnionComponentPole H T e)

/-- The finite-horizon union exit measure uses the same unique component. -/
def finiteUnionExit (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ)
    (e : FiniteUnionPole H (T : WithTop ℝ)) : Measure Point :=
  stripExit hlam hLam A (H.component (finiteUnionPoleIndex H T e)) T
    (finiteUnionComponentPole H T e)

/-- Green measures do not depend on a component representation once membership is certified. -/
theorem finiteUnionGreen_component hlam hLam
    (A : SmoothAutonomous lam Lam) H i
    T e :
    finiteUnionGreen hlam hLam A H T (componentPoleInclusion H i T e) =
      stripGreen hlam hLam A (H.component i) T e := by
  unfold finiteUnionGreen
  congr 1
  · rw [finiteUnionPoleIndex_inclusion]
  · exact (Subtype.heq_iff_coe_eq
      (fun p => by rw [finiteUnionPoleIndex_inclusion])).2 rfl

/-- Exit measures do not depend on a component representation once membership is certified. -/
theorem finiteUnionExit_component hlam hLam
    (A : SmoothAutonomous lam Lam) H i
    T e :
    finiteUnionExit hlam hLam A H T (componentPoleInclusion H i T e) =
      stripExit hlam hLam A (H.component i) T e := by
  unfold finiteUnionExit
  congr 1
  · rw [finiteUnionPoleIndex_inclusion]
  · exact (Subtype.heq_iff_coe_eq
      (fun p => by rw [finiteUnionPoleIndex_inclusion])).2 rfl

end

/-- Every finite-horizon componentwise union exit measure has mass one. -/
instance finiteUnionExit_isProbabilityMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ)
    (e : FiniteUnionPole H (T : WithTop ℝ)) :
    IsProbabilityMeasure (finiteUnionExit hlam hLam A H T e) := by
  unfold finiteUnionExit
  infer_instance

/-! # The genuine physical terminal and lateral boundary of a finite disjoint union -/

/-- Component face points remain boundary points of the entire open union. -/
theorem FiniteIntervalUnion.frontier_component_subset (H : FiniteIntervalUnion)
    i : frontier (H.component i).carrier ⊆ frontier H.carrier := by
  intro v hv
  rw [frontier, mem_sdiff, H.isOpen_carrier.interior_eq]
  refine ⟨closure_mono (H.component_subset i) (frontier_subset_closure hv), ?_⟩
  intro hmem
  obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
  by_cases hji : j = i
  · subst j
    exact Set.disjoint_left.mp
      (disjoint_frontier_iff_isOpen.mpr (show IsOpen (H.component i).carrier
        from isOpen_Ioo)) hv hj
  · exact Set.disjoint_left.mp
      ((H.disjoint (Ne.symm hji)).closure_left (show IsOpen (H.component j).carrier
        from isOpen_Ioo)) (frontier_subset_closure hv) hj

/-- The prescribed physical union exit has the true velocity frontier. -/
def finiteUnionExitSet (H : FiniteIntervalUnion) (sMinus T : ℝ) : Set Point :=
  {p | p.time = T ∧ p.velocity 0 ∈ closure H.carrier} ∪
    {p | sMinus < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier H.carrier}

/-- Each interval exit lies on the union's prescribed exit. -/
theorem reconstructionExit_subset_finiteUnionExitSet H
    i sMinus T :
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
    exact hp.2.2

/-- The genuine union exit is Borel. -/
theorem measurableSet_finiteUnionExitSet H sMinus T :
    MeasurableSet (finiteUnionExitSet H sMinus T) := by
  apply MeasurableSet.union
  · exact (isClosed_eq continuous_time continuous_const).measurableSet.inter
      (isClosed_closure.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable)
  · convert ((isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isOpen_lt continuous_time continuous_const).measurableSet).inter
      (isClosed_frontier.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable) using 1
    ext p
    simp
    tauto

/-- The componentwise exit is supported on the actual union exit, with no lower-time defect. -/
theorem finiteUnionExit_compl_exit
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H sMinus T
    e (he : sMinus ≤ e.1.time) :
    finiteUnionExit hlam hLam A H T e (finiteUnionExitSet H sMinus T)ᶜ = 0 := by
  have hp := (strip_exit_probability hlam hLam A
    (H.component (finiteUnionPoleIndex H T e)) sMinus T
    (finiteUnionComponentPole H T e) he).2.1
  apply le_antisymm _ zero_le
  apply (measure_mono (compl_subset_compl.mpr
    (reconstructionExit_subset_finiteUnionExitSet H _ sMinus T))).trans
  exact le_of_eq hp

/-! # Internal velocity faces and the exact terminal/lateral boundary split -/

/-- The internal restart boundary uses strict physical time and the larger open velocity set. -/
def finiteUnionInternalExit (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ) : Set Point :=
  {p | sMinus < p.time ∧ p.time < T ∧
    p.velocity 0 ∈ frontier H1.carrier ∩ H2.carrier}

/-- The internal restart boundary is part of the smaller strip's prescribed exit. -/
theorem finiteUnionInternalExit_subset_exit H1 H2 sMinus T :
    finiteUnionInternalExit H1 H2 sMinus T ⊆ finiteUnionExitSet H1 sMinus T :=
  fun _ hp => Or.inr ⟨hp.1, hp.2.1, hp.2.2.1⟩

/-- The internal restart set is Borel in physical coordinates. -/
theorem measurableSet_finiteUnionInternalExit H1 H2 sMinus T :
    MeasurableSet (finiteUnionInternalExit H1 H2 sMinus T) := by
  unfold finiteUnionInternalExit
  convert ((isOpen_lt continuous_const continuous_time).measurableSet.inter
    (isOpen_lt continuous_time continuous_const).measurableSet).inter
    ((isClosed_frontier.measurableSet.inter H2.isOpen_carrier.measurableSet).preimage
      ((continuous_apply 0).comp continuous_velocity).measurable) using 1
  ext p
  simp
  tauto

open scoped ENNReal

/-! # Borel dependence of componentwise union measures -/

/-- A measurable family on each certified component is measurable on the physical union. -/
theorem finiteUnion_component_family_measurable
    H T
    (f : ∀ i, StripPole (H.component i) T → Measure Point)
    (hf : ∀ i, Measurable (f i)) :
    Measurable (fun e =>
      f (finiteUnionPoleIndex H T e) (finiteUnionComponentPole H T e)) := by
  classical
  apply Measure.measurable_measure.mpr
  intro B hB
  let D i : Set (FiniteUnionPole H T) :=
    {e | e.1.velocity 0 ∈ (H.component i).carrier}
  have hD i : MeasurableSet (D i) :=
    isOpen_Ioo.measurableSet.preimage
      (((continuous_apply 0).comp continuous_velocity).measurable.comp measurable_subtype_coe)
  let g i e :=
    if h : e ∈ D i then f i ⟨e.1, e.2.1, h⟩ B else 0
  have hg (i : Fin H.count) : Measurable (g i) := by
    have hp : Measurable (fun e : D i => (⟨e.1.1, e.1.2.1, e.2⟩ :
        StripPole (H.component i) T)) :=
      (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    exact Measurable.dite
      (((Measure.measurable_measure.mp (hf i)) B hB).comp hp) measurable_const (hD i)
  have heq (e : FiniteUnionPole H T) :
      f (finiteUnionPoleIndex H T e) (finiteUnionComponentPole H T e) B =
        ∑ i : Fin H.count, g i e := by
    symm
    rw [Finset.sum_eq_single (finiteUnionPoleIndex H T e)]
    · dsimp [g]
      have hmem : e ∈ D (finiteUnionPoleIndex H T e) := H.mem_componentIndex _ e.2.2
      rw [dite_eq_left hmem]
      rfl
    · intro j _ hji
      dsimp [g]
      rw [dite_eq_right]
      intro hj
      exact hji (H.componentIndex_eq e.2.2 j hj).symm
    · intro hn
      exact False.elim (hn (Finset.mem_univ _))
  rw [funext heq]
  exact Finset.measurable_sum _ (fun i _ => hg i)

/-- The actual Green family of a finite union has Borel pole dependence. -/
theorem finiteUnionGreen_measurable
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H T :
    Measurable (finiteUnionGreen hlam hLam A H T) := finiteUnion_component_family_measurable H T
    (fun i => stripGreen hlam hLam A (H.component i) T)
    (fun i => Measure.measurable_measure.mpr
      (stripGreen_measurable_apply hlam hLam A (H.component i) T))

/-- The actual finite-horizon exit family of a finite union has Borel pole dependence. -/
theorem finiteUnionExit_measurable
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H T :
    Measurable (finiteUnionExit hlam hLam A H T) := finiteUnion_component_family_measurable H T
    (fun i => stripExit hlam hLam A (H.component i) T)
    (fun i => stripExit_measurable hlam hLam A (H.component i) T)

/-! # Actual Green and exit mixtures with the restored strict source support condition -/

section
variable {lam Lam : ℝ}

/-- The componentwise union Green mixture is the actual measurable measure integral. -/
def finiteUnionGreenMixture (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : WithTop ℝ)
    (nu : Measure (FiniteUnionPole H T)) : Measure Point :=
  nu.bind (finiteUnionGreen hlam hLam A H T)

/-- The componentwise union exit mixture is the same measurable integral of actual exits. -/
def finiteUnionExitMixture (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ)
    (nu : Measure (FiniteUnionPole H (T : WithTop ℝ))) : Measure Point :=
  nu.bind (finiteUnionExit hlam hLam A H T)

/-- With the source support restored, the whole exit mixture sits on the prescribed exit. -/
theorem finiteUnionExitMixture_compl_exit hlam hLam
    (A : SmoothAutonomous lam Lam) H sMinus T
    nu
    (hnu : ∀ᵐ e ∂nu, sMinus < e.1.time) :
    finiteUnionExitMixture hlam hLam A H T nu (finiteUnionExitSet H sMinus T)ᶜ = 0 := by
  unfold finiteUnionExitMixture
  rw [Measure.bind_apply
    (measurableSet_finiteUnionExitSet H sMinus T).compl
    (finiteUnionExit_measurable hlam hLam A H T).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hnu] with e he
  exact finiteUnionExit_compl_exit hlam hLam A H sMinus T e he.le

end

/-! # Actual internal-exit restart measure and its restored starting-strip support -/

/-- Include a smaller-union pole into the larger union at the identical physical point. -/
def finiteUnionNestedPoleInclusion (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) (T : WithTop ℝ)
    (e : FiniteUnionPole H1 T) : FiniteUnionPole H2 T :=
  ⟨e.1, e.2.1, hsub e.2.2⟩

/-- The pole inclusion is Borel; it does not alter time, position or velocity. -/
theorem measurable_finiteUnionNestedPoleInclusion H1 H2
    hsub T :
    Measurable (finiteUnionNestedPoleInclusion H1 H2 hsub T) :=
  measurable_subtype_coe.subtype_mk

section
variable {lam Lam : ℝ}

/-- The internal restart measure is precisely the actual smaller exit restricted to Sigma. -/
def finiteUnionRestartMeasure (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ)
    (nu : Measure (FiniteUnionPole H1 (T : WithTop ℝ))) : Measure Point :=
  (finiteUnionExitMixture hlam hLam A H1 T nu).restrict
    (finiteUnionInternalExit H1 H2 sMinus T)

/-- Every restart occurs strictly after the common lower time and inside the larger velocity set. -/
theorem finiteUnionRestartMeasure_ae_valid hlam hLam
    (A : SmoothAutonomous lam Lam) H1 H2 sMinus T
    nu :
    ∀ᵐ p ∂finiteUnionRestartMeasure hlam hLam A H1 H2 sMinus T nu,
      sMinus < p.time ∧ p.time < T ∧ p.velocity 0 ∈ H2.carrier := by
  filter_upwards [ae_restrict_mem
    (measurableSet_finiteUnionInternalExit H1 H2 sMinus T)] with p hp
  exact ⟨hp.1, hp.2.1, hp.2.2.2⟩

end

/-! # The internal-exit measure on the existing larger-strip pole carrier -/

/-- The finite-horizon pole predicate is Borel in physical coordinates. -/
theorem measurableSet_finiteUnionPole (H : FiniteIntervalUnion) (T : ℝ) :
    MeasurableSet {p : Point | (p.time : WithTop ℝ) < T ∧ p.velocity 0 ∈ H.carrier} := by
  have ht : {p : Point | (p.time : WithTop ℝ) < T} = {p | p.time < T} := by simp
  rw [show {p : Point | (p.time : WithTop ℝ) < T ∧ p.velocity 0 ∈ H.carrier} =
    {p | (p.time : WithTop ℝ) < T} ∩ {p | p.velocity 0 ∈ H.carrier} from rfl, ht]
  exact (measurableSet_lt continuous_time.measurable measurable_const).inter
    (H.isOpen_carrier.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- The restart measure on valid larger-strip poles is the actual subtype pullback. -/
def finiteUnionRestartPoleMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ)
    (nu : Measure (FiniteUnionPole H1 (T : WithTop ℝ))) :
    Measure (FiniteUnionPole H2 (T : WithTop ℝ)) :=
  (finiteUnionRestartMeasure hlam hLam A H1 H2 sMinus T nu).comap Subtype.val

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory ProbabilityTheory HypoellipticAleksandrov
open scoped Classical

/-! # Actual physical union kernels for alternating visits

Both kernels vanish outside the smaller open spacetime strip. Strict lower-time
support is retained when converting to the existing valid-pole carrier.
-/

/-- The actual open spacetime carrier of an alternating visit. -/
def visitPoleSet (H : FiniteIntervalUnion) (s T : ℝ) : Set Point :=
  {p | s < p.time ∧ p.time < T ∧ p.velocity 0 ∈ H.carrier}

section
variable (H : FiniteIntervalUnion) (s T : ℝ)

/-- The visit pole carrier is measurable in physical coordinates. -/
theorem measurableSet_visitPoleSet :
    MeasurableSet (visitPoleSet H s T) :=
      (isOpen_lt continuous_const continuous_time).measurableSet.inter
        ((isOpen_lt continuous_time continuous_const).measurableSet.inter
          (H.isOpen_carrier.measurableSet.preimage
            ((continuous_apply 0).comp continuous_velocity).measurable))

/-- A visit pole is a union pole; its strict lower-time condition is kept in the source type. -/
def visitPoleInclusion
    (p : visitPoleSet H s T) : FiniteUnionPole H (T : WithTop ℝ) :=
  ⟨p.1, WithTop.coe_lt_coe.mpr p.2.2.1, p.2.2.2⟩

/-- The physical inclusion preserves measurability. -/
theorem measurable_visitPoleInclusion :
    Measurable (visitPoleInclusion H s T) := measurable_subtype_coe.subtype_mk

end

/-- Extend a Borel measure family by zero outside its measurable physical pole carrier. -/
def visitExtendKernel (D : Set Point) (hD : MeasurableSet D)
    (f : D → Measure Point) (hf : Measurable f) : Kernel Point Point where
  toFun := fun p => if hp : p ∈ D then f ⟨p, hp⟩ else 0
  measurable' := Measurable.dite hf measurable_const hD

section
variable {lam Lam : ℝ}

/-- Actual finite-union Green kernel, with zero extension beyond the open visit carrier. -/
def visitUnionGreenKernel (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (s T : ℝ) :
    Kernel Point Point :=
  visitExtendKernel (visitPoleSet H s T) (measurableSet_visitPoleSet H s T)
    (fun p => finiteUnionGreen hlam hLam A H T (visitPoleInclusion H s T p))
    ((finiteUnionGreen_measurable hlam hLam A H T).comp
      (measurable_visitPoleInclusion H s T))

/-- Actual finite-union exit kernel, with zero extension beyond the open visit carrier. -/
def visitUnionExitKernel (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (s T : ℝ) :
    Kernel Point Point :=
  visitExtendKernel (visitPoleSet H s T) (measurableSet_visitPoleSet H s T)
    (fun p => finiteUnionExit hlam hLam A H T (visitPoleInclusion H s T p))
    ((finiteUnionExit_measurable hlam hLam A H T).comp
      (measurable_visitPoleInclusion H s T))

end

/-- Uniform finiteness of the actual zero-extended exit kernel. -/
instance visitUnionExitKernel_isFiniteKernel
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (s T : ℝ) :
    IsFiniteKernel (visitUnionExitKernel hlam hLam A H s T) := by
  refine ⟨1, by simp only [ENNReal.one_lt_top], ?_⟩
  intro p
  change (if hp : p ∈ visitPoleSet H s T then
    finiteUnionExit hlam hLam A H T
      (visitPoleInclusion H s T ⟨p, hp⟩) else 0) univ ≤ 1
  split
  · simp only [measure_univ, le_refl]
  · exact zero_le

/-- The actual union Green measure has the same finite-time mass bound as its component. -/
theorem visitUnionGreen_mass_le
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H (T : ℝ)
    p :
    finiteUnionGreen hlam hLam A H T p univ ≤ ENNReal.ofReal (T - p.1.time) :=

  stripGreenOfKernel_finite_time_mass (H.component (finiteUnionPoleIndex H (↑T) p)) _ T (finiteUnionComponentPole H T p)

/-- Every physical Green-kernel mass is bounded by the common strip time length. -/
theorem visitUnionGreenKernel_mass_le
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H s T p :
    visitUnionGreenKernel hlam hLam A H s T p univ ≤
      ENNReal.ofReal (T - s) := by
  change (if hp : p ∈ visitPoleSet H s T then
    finiteUnionGreen hlam hLam A H T
      (visitPoleInclusion H s T ⟨p, hp⟩) else 0) univ ≤ _
  split
  · rename_i hp
    apply (visitUnionGreen_mass_le hlam hLam A H T
      (visitPoleInclusion H s T ⟨p, hp⟩)).trans
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_sub_left hp.1.le T
  · exact zero_le

/-- The strict physical lower time gives a uniform finite bound on the Green kernel. -/
instance visitUnionGreenKernel_isFiniteKernel
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (s T : ℝ) :
    IsFiniteKernel (visitUnionGreenKernel hlam hLam A H s T) :=
  ⟨ENNReal.ofReal (T - s), ENNReal.ofReal_lt_top,
    visitUnionGreenKernel_mass_le hlam hLam A H s T⟩

/-! # No-loss conversion from physical measures to subtype pole mixtures -/

/-- Pulling a supported physical measure to its pole subtype and mapping it back loses no mass. -/
theorem visitPoleMeasure_map_comap D (hD : MeasurableSet D)
    (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ D) :
    (mu.comap (Subtype.val : D → Point)).map Subtype.val = mu := by
  rw [map_comap_subtype_coe hD, Measure.restrict_eq_self_of_ae_mem hmu]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory

/-! # Exact physical visit mixtures on the finite-union pole carrier used by nested strips -/

/-- Pull back an actual physical source to the existing finite-union pole subtype. -/
def visitUnionPoleMeasure (H : FiniteIntervalUnion) (T : ℝ) (mu : Measure Point) :
    Measure (FiniteUnionPole H (T : WithTop ℝ)) := mu.comap Subtype.val

section
variable (H : FiniteIntervalUnion) (s T : ℝ) (mu : Measure Point)
  (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet H s T)
include hmu

/-- Mapping the union poles back recovers the entire supported physical source. -/
theorem visitUnionPoleMeasure_map :
    (visitUnionPoleMeasure H T mu).map Subtype.val = mu := by
  apply visitPoleMeasure_map_comap _ (measurableSet_finiteUnionPole H T)
  exact hmu.mono fun p hp => ⟨WithTop.coe_lt_coe.mpr hp.2.1, hp.2.2⟩

/-- The lifted actual source has the strict lower-time support of the corrected nested theorem. -/
theorem visitUnionPoleMeasure_ae_time_gt :
    ∀ᵐ e ∂visitUnionPoleMeasure H T mu, s < e.1.time := by
  have ht := hmu.mono (fun p hp => hp.1)
  rw [← visitUnionPoleMeasure_map H s T mu hmu] at ht
  exact ((MeasurableEmbedding.subtype_coe (measurableSet_finiteUnionPole H T)).ae_map_iff).mp ht

end

/-- Any actual union-pole family has the same mixture as its strict physical zero extension. -/
theorem visitExtendKernel_comp_unionPole H s T
    f (hf : Measurable f)
    mu (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet H s T) :
    visitExtendKernel (visitPoleSet H s T) (measurableSet_visitPoleSet H s T)
      (fun p => f (visitPoleInclusion H s T p)) (hf.comp (measurable_visitPoleInclusion H s T))
      ∘ₘ mu = (visitUnionPoleMeasure H T mu).bind f := by
  classical
  let nu := visitUnionPoleMeasure H T mu
  let k := visitExtendKernel (visitPoleSet H s T) (measurableSet_visitPoleSet H s T)
    (fun p => f (visitPoleInclusion H s T p)) (hf.comp (measurable_visitPoleInclusion H s T))
  change mu.bind k = nu.bind f
  rw [← visitUnionPoleMeasure_map H s T mu hmu]
  apply (nested_bind_map nu Subtype.val measurable_subtype_coe k k.measurable).trans
  apply Measure.bind_congr_right
  filter_upwards [visitUnionPoleMeasure_ae_time_gt H s T mu hmu] with e he
  have hp : e.1 ∈ visitPoleSet H s T :=
    ⟨he, WithTop.coe_lt_coe.mp e.2.1, e.2.2⟩
  have hi : visitPoleInclusion H s T ⟨e.1, hp⟩ = e := Subtype.ext rfl
  change (if ht : e.1 ∈ visitPoleSet H s T then
    f (visitPoleInclusion H s T ⟨e.1, ht⟩) else 0) = f e
  rw [dite_eq_left hp, hi]

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (H : FiniteIntervalUnion) (s T : ℝ) (mu : Measure Point)
  (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet H s T)
include hmu

/-- The actual physical Green composition is exactly the nested theorem's Green mixture. -/
theorem visitUnionGreenKernel_comp_poles :
    visitUnionGreenKernel hlam hLam A H s T ∘ₘ mu =
      finiteUnionGreenMixture hlam hLam A H T (visitUnionPoleMeasure H T mu) :=
  visitExtendKernel_comp_unionPole H s T _ (finiteUnionGreen_measurable hlam hLam A H T)
    mu hmu

/-- The actual physical exit composition is exactly the nested theorem's exit mixture. -/
theorem visitUnionExitKernel_comp_poles :
    visitUnionExitKernel hlam hLam A H s T ∘ₘ mu =
      finiteUnionExitMixture hlam hLam A H T (visitUnionPoleMeasure H T mu) :=
  visitExtendKernel_comp_unionPole H s T _ (finiteUnionExit_measurable hlam hLam A H T)
    mu hmu

end

open Parabolic
open SectionTwo TheoremA Evolution

/-! # Physical smoothness after exchanging the native diffused and transported coordinates -/

/-- The coordinate exchange is a smooth linear map on the existing Euclidean packing. -/
def nestedSwapPacked : EvolutionVec 1 → EvolutionVec 1 := fun x =>
  (evolutionProdCLE 1).symm
    ((evolutionProdCLE 1 x).1, (evolutionProdCLE 1 x).2.2, (evolutionProdCLE 1 x).2.1)

/-- The packed exchange is globally C-infinity. -/
theorem nestedSwapPacked_contDiff : ContDiff ℝ (⊤ : ℕ∞) nestedSwapPacked :=
  (evolutionProdCLE 1).symm.contDiff.comp
    ((evolutionProdCLE 1).contDiff.fst.prodMk
      ((evolutionProdCLE 1).contDiff.snd.snd.prodMk (evolutionProdCLE 1).contDiff.snd.fst))

/-- The packed linear exchange is exactly the established physical coordinate exchange. -/
theorem nestedSwapPacked_physical x :
    evolutionHomeomorph 1 (nestedSwapPacked x) = sectionTwoPoint (evolutionHomeomorph 1 x) := by
  simp [-evolutionProdCLE_symm_apply, nestedSwapPacked, evolutionHomeomorph, sectionTwoPoint]
  rfl

section
variable {u : Point → ℝ} {D : Set Point}

/-- Native smoothness transfers to physical smoothness on the exchanged open set. -/
theorem nested_physical_contDiffOn
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' D)) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((u ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' (sectionTwoPoint ⁻¹' D)) := by
  have hs := hu.comp nestedSwapPacked_contDiff.contDiffOn (by
    intro x hx
    change evolutionHomeomorph 1 (nestedSwapPacked x) ∈ D
    rw [nestedSwapPacked_physical]
    exact hx)
  have heq : (u ∘ evolutionHomeomorph 1) ∘ nestedSwapPacked =
      (u ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1 := by
    funext x
    change u (evolutionHomeomorph 1 (nestedSwapPacked x)) = _
    rw [nestedSwapPacked_physical]
    rfl
  rwa [heq] at hs

/-- Raw physical smoothness on an open set supplies the literal C112 interface. -/
theorem nested_raw_isKineticC112On (hD : IsOpen D)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' D)) : IsKineticC112On u D := by
  apply isKineticC112On_of_contDiffOn hD
  refine hu.comp (evolutionProdCLE 1).contDiff.contDiffOn ?_
  intro x hx
  exact ⟨evolutionHomeomorph 1 x, hx, rfl⟩

end

/-! # Genuine bounded homogeneous potentials of compact exit probes -/

/-- The actual reconstruction of a compact probe has a uniform closed-slab bound and
the actual exit representation at every pole in that slab. -/
theorem exists_nested_homogeneous_potential
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H sMinus T (hT : sMinus < T)
    f :
    ∃ u : Point → ℝ,
      IsKineticC112On u (reconstructionStrip H (sMinus - 1) T) ∧
      (∀ p ∈ reconstructionStrip H (sMinus - 1) T, forwardScalarOperator A.a u p = 0) ∧
      ContinuousOn u (reconstructionClosedSlab H sMinus T) ∧
      (∃ C, 0 ≤ C ∧ ∀ p ∈ reconstructionClosedSlab H sMinus T, |u p| ≤ C) ∧
      EqOn u (exitProbePhysical f) (reconstructionExit H (sMinus - 1) T) ∧
      (∀ e, sMinus ≤ e.1.time →
        u e.1 = ∫ p, exitProbePhysical f p ∂stripExit hlam hLam A H T e) := by
  let E := stripEvolution hlam hLam A H
  have hE := stripEvolution_spec hlam hLam A H
  have hphi := exitProbePhysical_isKineticC112On f
    (reconstructionStrip H (sMinus - 1) T) (isOpen_reconstructionStrip H _ T)
  obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
  have hb : ∃ M, ∀ p ∈ reconstructionStrip H (sMinus - 1) T,
      |exitProbePhysical f p| ≤ M ∧
        |forwardScalarOperator A.a (exitProbePhysical f) p| ≤ M := ⟨M, fun p _ => hM p⟩
  obtain ⟨u, hform, hu, hop, hc, htrace⟩ := strip_bounded_source_reconstruction
    hlam hLam A H E hE (sMinus - 1) T (exitProbePhysical f) hphi
      (exitProbePhysical_continuous_compact f).1.continuousOn hb
  let p : Point := ⟨sMinus, 0, fun _ => (H.lo + H.hi) / 2⟩
  let e : StripPole H T := ⟨p, WithTop.coe_lt_coe.mpr hT, by
    change H.lo < (H.lo + H.hi) / 2 ∧ (H.lo + H.hi) / 2 < H.hi
    constructor <;> linarith [H.ordered]⟩
  have he : sMinus - 1 < e.1.time := by linarith
  refine ⟨u, nested_raw_isKineticC112On (isOpen_reconstructionStrip H _ T) hu,
    hop, hc.mono (reconstructionClosedSlab_subset_strip_union_exit H he),
    reconstruction_uniform_bound H E A (sMinus - 1) T e he
      (exitProbePhysical f) u hphi hb hform hc, htrace, ?_⟩
  intro ep hep
  have hvalue := stripExitOfRealization_probe_integral hlam hLam A H E hE T ep f
  have hformula := hform ep (by linarith)
  rw [integral_neg] at hformula
  change (∫ p, exitProbePhysical f p ∂stripExit hlam hLam A H T ep) =
    exitProbePhysical f ep.1 + ∫ p, forwardScalarOperator A.a (exitProbePhysical f) p
      ∂stripGreenOfKernel H E.2 T ep at hvalue
  linarith

/-! # Actual compact physical source potentials for the nested-strip identity -/

/-- The native source has genuine global C-infinity regularity in product coordinates. -/
theorem nested_native_probe_raw_smooth f :
    ContDiff ℝ (⊤ : ℕ∞) (rawLift (exitProbePhysical f ∘ sectionTwoPoint)) := by
  have hs := f.2.1.comp (evolutionProdCLE 1).symm.contDiff
  have heq : rawLift (exitProbePhysical f ∘ sectionTwoPoint) =
      f.1 ∘ (evolutionProdCLE 1).symm := rfl
  rwa [← heq] at hs

/-- Native past membership is exactly physical time and physical velocity membership. -/
theorem nested_mem_native_past H T (p : Point) :
    sectionTwoPoint p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T ↔
      p.time < T ∧ p.velocity 0 ∈ H.carrier := by
  simp only [evolutionPastOpenCylinder, mem_ofPred_eq, mem_movingDomain_iff,
    sub_zero, intervalDomain,
    PDE.mem_oneDimensionalAxisBox_iff, PDE.vecOneCoordinate, Interval.carrier, sectionTwoPoint]

/-- Compact interior physical sources satisfy the hypotheses of the actual native Duhamel
  theorem. -/
theorem nested_native_probe_source_support H T f
    (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}) :
    tsupport (exitProbePhysical f ∘ sectionTwoPoint) ⊆
      evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T := by
  intro p hp
  exact (nested_mem_native_past H T (sectionTwoPoint p)).mpr (hs ((tsupport_comp_subset_preimage _ (continuous_sectionTwoPoint 1)) hp))

/-- The physical compact-source potential is the actual native Duhamel integral after exchange. -/
def nestedSourcePotential (H : Interval) (E : StripEvolution H) (T : ℝ)
    (f : exitProbeSubmodule) : Point → ℝ :=
  duhamelPotential E.2 T (exitProbePhysical f ∘ sectionTwoPoint) ∘ sectionTwoPoint

/-- The compact-source potential has boundedness, physical C112 regularity and its true source
operator; none of those analytic conclusions is an input premise. -/
theorem nestedSourcePotential_regular_source
    {lam Lam} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) H E
    (hE : IsStripEvolution A H E) T f
    (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}) :
    (∃ C, 0 ≤ C ∧ ∀ p, |nestedSourcePotential H E T f p| ≤ C) ∧
      IsKineticC112On (nestedSourcePotential H E T f)
        {p | p.time < T ∧ p.velocity 0 ∈ H.carrier} ∧
      (∀ p, p.time < T → p.velocity 0 ∈ H.carrier →
        forwardScalarOperator A.a (nestedSourcePotential H E T f) p = -exitProbePhysical f p) := by
  obtain ⟨⟨-, C, hC, hb⟩, -, hsm, -, hop, -, -, -, -⟩ :=
    kinetic_duhamel (by omega) (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
      hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T (exitProbePhysical f ∘ sectionTwoPoint) (fun p => hfn _)
        (nested_native_probe_raw_smooth f)
        ((exitProbePhysical_continuous_compact f).2.comp_homeomorph (sectionTwoHomeomorph 1))
        (nested_native_probe_source_support H T f hs)
  refine ⟨⟨C, hC, fun p => hb _⟩, ?_, ?_⟩
  · have hh := by
      exact isKineticC112On_of_contDiffOn ((isOpen_duhamelCylinder (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)) (show Continuous (fun _ => 0) from continuous_const) T).preimage (continuous_sectionTwoPoint 1))
        (nested_physical_contDiffOn hsm)
    have hset : sectionTwoPoint ⁻¹'
        evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T =
        {p | p.time < T ∧ p.velocity 0 ∈ H.carrier} := by
      ext p
      exact nested_mem_native_past H T p
    rwa [hset] at hh
  · intro p ht hv
    have hswap := reconstruction_scalar_operator_swap A.a (nestedSourcePotential H E T f)
      (sectionTwoPoint p)
    rw [sectionTwoPoint_involutive] at hswap
    have heq : nestedSourcePotential H E T f ∘ sectionTwoPoint =
        duhamelPotential E.2 T (exitProbePhysical f ∘ sectionTwoPoint) := rfl
    rw [heq] at hswap
    rw [← hswap, hop (sectionTwoPoint p) ((nested_mem_native_past H T p).mpr ⟨ht, hv⟩)]
    rfl

/-! # Exact interval closure and the actual compact-source exit traces -/

/-- The native one-dimensional interval closure is exactly the physical scalar closed interval. -/
theorem nested_intervalDomain_closure_iff H v :
    v ∈ closure (intervalDomain H) ↔ H.lo ≤ v 0 ∧ v 0 ≤ H.hi := by
  let e := (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph
  have hset : intervalDomain H = e ⁻¹' Ioo H.lo H.hi := by
    ext w
    rw [intervalDomain, PDE.mem_oneDimensionalAxisBox_iff]
    rfl
  rw [hset, ← e.preimage_closure, closure_Ioo H.ordered.ne]
  rfl

/-- Either scalar endpoint is a genuine native velocity frontier point. -/
theorem nested_intervalDomain_frontier_of_endpoint H v
    (hv : v 0 = H.lo ∨ v 0 = H.hi) : v ∈ frontier (intervalDomain H) := by
  rw [frontier,
    (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)).interior_eq]
  refine ⟨(nested_intervalDomain_closure_iff H v).mpr ?_, ?_⟩
  · rcases hv with hv | hv <;> rw [hv]
    · exact ⟨le_rfl, H.ordered.le⟩
    · exact ⟨H.ordered.le, le_rfl⟩
  · intro hm
    have hb := PDE.mem_oneDimensionalAxisBox_iff.mp hm
    change H.lo < v 0 ∧ v 0 < H.hi at hb
    rcases hv with hv | hv <;> rw [hv] at hb
    · exact lt_irrefl _ hb.1
    · exact lt_irrefl _ hb.2

/-- Compact source potentials are continuous on the literal physical closed past and zero
on both terminal and lateral exits of their own interval. -/
theorem nestedSourcePotential_continuous_zero_exit
    {lam Lam} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) H E
    (hE : IsStripEvolution A H E) T f
    (hfn : ∀ p, 0 ≤ exitProbePhysical f p)
    (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}) :
    ContinuousOn (nestedSourcePotential H E T f)
      {p | p.time ≤ T ∧ p.velocity 0 ∈ Icc H.lo H.hi} ∧
    (∀ p, p.time = T → nestedSourcePotential H E T f p = 0) ∧
    (∀ p, p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi →
      nestedSourcePotential H E T f p = 0) := by
  obtain ⟨-, -, -, -, -, hc, ht, hv, -⟩ :=
    kinetic_duhamel (by omega) (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
      hlam hLam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T (exitProbePhysical f ∘ sectionTwoPoint) (fun p => hfn _)
      (nested_native_probe_raw_smooth f) ((exitProbePhysical_continuous_compact f).2.comp_homeomorph
        (sectionTwoHomeomorph 1)) (nested_native_probe_source_support H T f hs)
  refine ⟨hc.comp (continuous_sectionTwoPoint 1).continuousOn ?_,
    fun p ↦ ht (sectionTwoPoint p), fun p hp => hv (sectionTwoPoint p) ?_⟩
  · intro p hp
    refine ⟨hp.1, ?_⟩
    rw [mem_closure_movingDomain_iff, sub_zero]
    exact (nested_intervalDomain_closure_iff H p.velocity).mpr hp.2
  · rw [mem_frontier_movingDomain_iff, sub_zero]
    exact nested_intervalDomain_frontier_of_endpoint H p.velocity hp

/-! # Literal Green representation of the actual compact-source potential -/

section
variable {lam Lam : ℝ}

/-- A compact physical probe is bounded Borel data on the existing physical point carrier. -/
def nestedProbeDatum (A : SmoothAutonomous lam Lam)
    (f : exitProbeSubmodule) : BoundedBorel Point :=
  ⟨exitProbePhysical f, (exitProbePhysical_continuous_compact f).1.measurable, by
    obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
    exact ⟨max M 0, le_max_right _ _, fun p => (hM p).1.trans (le_max_left _ _)⟩⟩

/-- Every valid pole has the same actual Green integral as its compact-source Duhamel value. -/
theorem nestedSourcePotential_eq_green (A : SmoothAutonomous lam Lam)
    H E T f
    e :
    nestedSourcePotential H E T f e.1 =
      ∫ p, exitProbePhysical f p ∂stripGreenOfKernel H E.2 T e :=
  stripSourcePotential_eq_green H E.2 T (nestedProbeDatum A f) e

end

/-- The actual compact-source potential is globally Borel before any regularity argument. -/
theorem nestedSourcePotential_measurable H E T
    f : Measurable (nestedSourcePotential H E T f) :=
      (measurable_duhamelPotential E.2 (intervalDomain_measurable H) continuous_const T
        (exitProbePhysical f ∘ sectionTwoPoint)
        ((exitProbePhysical_continuous_compact f).1.measurable.comp
          (continuous_sectionTwoPoint 1).measurable)).comp
            (continuous_sectionTwoPoint 1).measurable

/-- Compact probes are integrable for every finite physical measure used in decomposition. -/
theorem nestedProbe_integrable {lam Lam} (A : SmoothAutonomous lam Lam)
    f (μ : Measure Point) [IsFiniteMeasure μ] :
    Integrable (exitProbePhysical f) μ := by
  obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
  apply Integrable.mono' (integrable_const M)
    (exitProbePhysical_continuous_compact f).1.measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun p => (hM p).1)

section
variable (H1 H2 : Interval)

/-- Smaller-strip interior points lie in the physical closed past of the larger interval. -/
theorem nested_strip_union_exit_subset_closed
    (hsub : H1.carrier ⊆ H2.carrier) sMinus T :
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
def nestedPoleInclusion (hsub : H1.carrier ⊆ H2.carrier)
    (T : WithTop ℝ) (e : StripPole H1 T) : StripPole H2 T :=
  ⟨e.1, e.2.1, hsub e.2.2⟩

end

/-! # The actual larger-strip source potential restricted to the smaller strip -/

/-! # Compact-source nested identity with the actual internal-exit restriction -/

/-- Internal exits for a pair of single intervals in physical coordinates. -/
def nestedIntervalInternalExit (H1 H2 : Interval) (sMinus T : ℝ) : Set Point :=
  {p | sMinus < p.time ∧ p.time < T ∧
    (p.velocity 0 = H1.lo ∨ p.velocity 0 = H1.hi) ∧ p.velocity 0 ∈ H2.carrier}

/-- The actual interval internal-exit set is Borel. -/
theorem measurableSet_nestedIntervalInternalExit H1 H2 sMinus T :
    MeasurableSet (nestedIntervalInternalExit H1 H2 sMinus T) := by
  have hv : Measurable (fun p : Point => p.velocity 0) :=
    ((continuous_apply 0).comp continuous_velocity).measurable
  exact (measurableSet_lt measurable_const continuous_time.measurable).inter
    ((measurableSet_lt continuous_time.measurable measurable_const).inter
      (((measurableSet_eq_fun hv measurable_const).union
        (measurableSet_eq_fun hv measurable_const)).inter
        (isOpen_Ioo.measurableSet.preimage hv)))

open scoped ENNReal

/-! # Uniform finite mass of actual Green mixtures on finite interval unions -/

/-- A finite union's mass constant depends only on its interval lengths and ellipticity. -/
def finiteUnionGreenMassBound (lam : ℝ) (H : FiniteIntervalUnion) : ℝ≥0∞ :=
  ∑ i : Fin H.count, ENNReal.ofReal (((H.component i).hi - (H.component i).lo) ^ 2 /
    (2 * lam))

/-- The geometric finite-union mass constant is finite. -/
theorem finiteUnionGreenMassBound_ne_top lam H :
    finiteUnionGreenMassBound lam H ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)

/-- Every actual union Green pole has the same uniform finite mass bound. -/
theorem finiteUnionGreen_mass_le
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H T
    e :
    finiteUnionGreen hlam hLam A H T e univ ≤ finiteUnionGreenMassBound lam H := by
  let i := finiteUnionPoleIndex H T e
  let I := H.component i
  let ep := finiteUnionComponentPole H T e
  have hv := ep.2.2
  change I.lo < e.1.velocity 0 ∧ e.1.velocity 0 < I.hi at hv
  apply (stripGreen_quadratic_mass hlam hLam A I T ep).trans
  apply (show ENNReal.ofReal ((e.1.velocity 0 - I.lo) * (I.hi - e.1.velocity 0) /
    (2 * lam)) ≤ ENNReal.ofReal ((I.hi - I.lo) ^ 2 / (2 * lam)) from
    ENNReal.ofReal_le_ofReal
      ((div_le_div_iff_of_pos_right (by positivity : 0 < 2 * lam)).mpr (by nlinarith))).trans
  exact Finset.single_le_sum
    (f := fun j => ENNReal.ofReal
      (((H.component j).hi - (H.component j).lo) ^ 2 / (2 * lam)))
    (fun _ _ => zero_le) (Finset.mem_univ i)

/-! # The genuine internal restart measure on larger interval poles -/

/-- The larger-interval restart measure is the subtype pullback of the actual restricted exit. -/
def nestedIntervalRestartPoles
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) : Measure (StripPole H2 (T : WithTop ℝ)) :=
  ((stripExit hlam hLam A H1 T e).restrict
    (nestedIntervalInternalExit H1 H2 sMinus T)).comap Subtype.val

/-- The actual restart pole measure is finite. -/
instance nestedIntervalRestartPoles_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) :
    IsFiniteMeasure (nestedIntervalRestartPoles hlam hLam A H1 H2 sMinus T e) := by
  unfold nestedIntervalRestartPoles
  infer_instance

/-- The finite pole predicate for an interval is a Borel set in physical coordinates. -/
theorem measurableSet_nestedIntervalPole (H : Interval) (T : ℝ) :
    MeasurableSet {p : Point | (p.time : WithTop ℝ) < T ∧ p.velocity 0 ∈ H.carrier} := by
  convert (isOpen_stripPast H T).measurableSet using 1
  ext p
  exact and_congr WithTop.coe_lt_coe Iff.rfl

section
variable {lam Lam : ℝ}

/-- The restart poles recover precisely the actual smaller exit restricted to the internal face. -/
theorem nestedIntervalRestartPoles_map hlam hLam
    (A : SmoothAutonomous lam Lam) H1 H2 sMinus T
    e :
    (nestedIntervalRestartPoles hlam hLam A H1 H2 sMinus T e).map Subtype.val =
      (stripExit hlam hLam A H1 T e).restrict
        (nestedIntervalInternalExit H1 H2 sMinus T) := by
  refine (map_comap_subtype_coe (measurableSet_nestedIntervalPole H2 T) _).trans ?_
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [ae_restrict_mem
    (measurableSet_nestedIntervalInternalExit H1 H2 sMinus T)] with p hp
  exact ⟨WithTop.coe_lt_coe.mpr hp.2.1, hp.2.2.2⟩

/-- The larger Green mixture of internal restart poles is the actual measurable measure bind. -/
def nestedIntervalRestartGreen (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) : Measure Point :=
  (nestedIntervalRestartPoles hlam hLam A H1 H2 sMinus T e).bind
    (stripGreen hlam hLam A H2 T)

end

/-- Uniform interval geometry makes the actual restart Green mixture finite. -/
instance nestedIntervalRestartGreen_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ)
    (e : StripPole H1 (T : WithTop ℝ)) :
    IsFiniteMeasure (nestedIntervalRestartGreen hlam hLam A H1 H2 sMinus T e) := by
  let τ := nestedIntervalRestartPoles hlam hLam A H1 H2 sMinus T e
  let C := finiteUnionGreenMassBound lam H2.toFiniteUnion
  have hb (ep : StripPole H2 (T : WithTop ℝ)) :
      stripGreen hlam hLam A H2 T ep univ ≤ C := by
    let i : Fin H2.toFiniteUnion.count := ⟨0, by change 0 < 1; omega⟩
    have h := finiteUnionGreen_mass_le hlam hLam A H2.toFiniteUnion T
      (componentPoleInclusion H2.toFiniteUnion i T ep)
    have hc := congrArg (fun ρ : Measure Point => ρ univ)
      (finiteUnionGreen_component hlam hLam A H2.toFiniteUnion i T ep)
    exact hc ▸ h
  constructor
  change τ.bind (stripGreen hlam hLam A H2 T) univ < ⊤
  rw [Measure.bind_apply MeasurableSet.univ]
  · apply (lintegral_mono hb).trans_lt
    rw [lintegral_const]
    exact ENNReal.mul_lt_top
      (lt_top_iff_ne_top.mpr (finiteUnionGreenMassBound_ne_top lam H2.toFiniteUnion))
      (measure_lt_top τ univ)
  · exact (Measure.measurable_measure.mpr (fun B hB =>
      stripGreen_measurable_apply hlam hLam A H2 T B hB)).aemeasurable

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
