module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Autonomous.FiniteUnionPointRestartPolesComponent
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import Mathlib.Topology.Connected.Basic
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import HypoellipticAleksandrov.Autonomous.NestedIntervalDomainFrontierOfEndpoint
public import HypoellipticAleksandrov.Autonomous.ClockMapVelocityLine
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import HypoellipticAleksandrov.Holder.IsComparable
public import Mathlib.Tactic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecificLimits.Basic
public import HypoellipticAleksandrov.Decay.Kphysical
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Classical Topology ENNReal MatrixOrder

namespace KineticAleksandrovChallenge

/-- Restart mixture transport through a certified component inclusion.
The Green and exit consumers discharge the component-family equality by their proved APIs. -/
theorem nested_restart_bind_component {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (i : Fin H1.count) (j : Fin H2.count) (hsub : (H1.component i).carrier ⊆ (H2.component j).carrier) (sMinus T : ℝ) (e : StripPole (H1.component i) T) (he : sMinus < e.1.time) (k : FiniteUnionPole H2 T → Measure Point) (hk : Measurable k) (l : StripPole (H2.component j) T → Measure Point) (hl : ∀ ep, k (componentPoleInclusion H2 j T ep) = l ep):
    (finiteUnionPointRestartPoles A H1 H2 sMinus T
      (componentPoleInclusion H1 i T e)).bind k =
      (nestedIntervalRestartPoles A
        (H1.component i) (H2.component j) sMinus T e).bind l := (congrArg (fun μ => μ.bind k) (finiteUnionPointRestartPoles_component
 A H1 H2 i j hsub sMinus T e he)).trans ((nested_bind_map _ _ (measurable_componentPoleInclusion H2 j T) k hk).trans
    (Measure.bind_congr_right (Filter.Eventually.of_forall hl)))

/-- Union and component frontiers coincide on the closure of the chosen component. -/
theorem FiniteIntervalUnion.mem_frontier_on_component_closure (H : FiniteIntervalUnion)
    (i : Fin H.count) {v : ℝ} (hv : v ∈ closure (H.component i).carrier) :
    v ∈ frontier H.carrier ↔ v ∈ frontier (H.component i).carrier := by
  rw [frontier, H.isOpen_carrier.interior_eq, frontier,
    (show IsOpen (H.component i).carrier from isOpen_Ioo).interior_eq]
  simp
  exact ⟨fun h => ⟨hv, fun hm => h.2 (H.component_subset i hm)⟩,
    fun h => ⟨closure_mono (H.component_subset i) hv,
      fun hm => h.2 ((H.mem_carrier_on_component_closure i hv).mp hm)⟩⟩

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
    simp
  constructor
  · rintro (hp | hp)
    · exact Or.inl ⟨hp.1, hv⟩
    · exact Or.inr ⟨hp.1, hp.2.1, hfaces.mp (hf.mp hp.2.2)⟩
  · rintro (hp | hp)
    · exact Or.inl ⟨hp.1, closure_mono (H.component_subset i) hcl⟩
    · exact Or.inr ⟨hp.1, hp.2.1, hf.mpr (hfaces.mpr hp.2.2)⟩

/-- The literal nested identities hold for every physical pole of a finite interval union. -/
theorem strip_nested_union_point {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ) (e : FiniteUnionPole H1 T) (he : sMinus < e.1.time):
    finiteUnionGreen A H2 T
      (finiteUnionNestedPoleInclusion H1 H2 hsub T e) =
      finiteUnionGreen A H1 T e +
        (finiteUnionPointRestartPoles A H1 H2 sMinus T e).bind
          (finiteUnionGreen A H2 T) ∧
    finiteUnionExit A H2 T
      (finiteUnionNestedPoleInclusion H1 H2 hsub T e) =
      (finiteUnionExit A H1 T e).restrict (finiteUnionExitSet H2 sMinus T) +
        (finiteUnionPointRestartPoles A H1 H2 sMinus T e).bind
          (finiteUnionExit A H2 T) := by
  let i := finiteUnionPoleIndex H1 T e
  let ep := finiteUnionComponentPole H1 T e
  obtain ⟨j, hij⟩ := H1.component_contained H2 hsub i
  -- Both actual union measure identities hold on every certified nested component.
  have nested_union_component_identity : let ep := componentPoleInclusion H1 i T ep
      let eb := finiteUnionNestedPoleInclusion H1 H2 hsub T ep
      let τ := finiteUnionPointRestartPoles A H1 H2 sMinus T ep
      finiteUnionGreen A H2 T eb =
        finiteUnionGreen A H1 T ep +
          τ.bind (finiteUnionGreen A H2 T) ∧
      finiteUnionExit A H2 T eb =
        (finiteUnionExit A H1 T ep).restrict
          (finiteUnionExitSet H2 sMinus T) + τ.bind (finiteUnionExit A H2 T) := by
    let e2 := nestedPoleInclusion (H1.component i) (H2.component j) hij T ep
    -- A nested union inclusion and certified component inclusion are the same physical pole.
    have finiteUnionNestedPoleInclusion_component : finiteUnionNestedPoleInclusion H1 H2 hsub T (componentPoleInclusion H1 i T ep) =
          componentPoleInclusion H2 j T
            (nestedPoleInclusion (H1.component i) (H2.component j) hij T ep) := by rfl
    have hp := finiteUnionNestedPoleInclusion_component
    -- The larger union and larger component exits give identical restrictions of a smaller exit.
    exact ⟨((congrArg (finiteUnionGreen A H2 T) hp).trans
      (finiteUnionGreen_component A H2 j T e2)).trans ((nestedIntervalGreen_identity A
        (H1.component i) (H2.component j) hij sMinus T ep he).trans
          (congrArg₂ (· + ·) (finiteUnionGreen_component A H1 i T ep).symm (nested_restart_bind_component A H1 H2 i j hij sMinus T ep he
      (finiteUnionGreen A H2 T)
      (finiteUnionGreen_measurable A H2 T)
      (stripGreen A (H2.component j) T)
      (finiteUnionGreen_component A H2 j T)).symm)), ((congrArg (finiteUnionExit A H2 T) hp).trans
      (finiteUnionExit_component A H2 j T e2)).trans ((nestedIntervalExit_identity A
        (H1.component i) (H2.component j) hij sMinus T ep he).trans
          (congrArg₂ (· + ·) ((congrArg (fun μ =>
      μ.restrict (finiteUnionExitSet H2 sMinus T)) (finiteUnionExit_component A H1 i T ep)).trans
        (by
            apply Measure.restrict_congr_set
            filter_upwards [nested_exit_ae_larger_slab A
              (H1.component i) (H2.component j) hij sMinus T ep he.le] with p hp
            exact propext (H2.exit_on_component_closure j sMinus T p hp.2.2))).symm (nested_restart_bind_component A H1 H2 i j hij sMinus T ep he
      (finiteUnionExit A H2 T)
      (finiteUnionExit_measurable A H2 T)
      (stripExit A (H2.component j) T)
      (finiteUnionExit_component A H2 j T)).symm))⟩
  have hh := nested_union_component_identity
  assumption

/-- Pulling a supported physical measure to its pole subtype and mapping it back loses no mass. -/
theorem visitPoleMeasure_map_comap (D : Set Point) (hD : MeasurableSet D)
    (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ D) :
    (mu.comap (Subtype.val : D → Point)).map Subtype.val = mu := by
  rw [map_comap_subtype_coe hD, Measure.restrict_eq_self_of_ae_mem hmu]

/-- Mapping the union poles back recovers the entire supported physical source. -/
theorem enlargedUnionPoleMeasure_map (H : FiniteIntervalUnion) (T : ℝ) (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T) :
    (visitUnionPoleMeasure H T mu).map Subtype.val = mu := by
  apply visitPoleMeasure_map_comap _ (measurableSet_finiteUnionPole H T)
  exact hmu.mono fun p hp => ⟨WithTop.coe_lt_coe.mpr hp.1, hp.2⟩

/-- Any actual union-pole family has the same mixture as its physical zero extension. -/
theorem enlargedExtendKernel_comp_unionPole (H : FiniteIntervalUnion) (T : ℝ)
    (f : FiniteUnionPole H T → Measure Point) (hf : Measurable f)
    (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T) :
    visitExtendKernel (enlargedVisitPoleSet H T) (measurableSet_enlargedVisitPoleSet H T)
      (fun p => f (enlargedVisitPole H T p)) (hf.comp (measurable_enlargedVisitPole H T))
      ∘ₘ mu = (visitUnionPoleMeasure H T mu).bind f := by
  classical
  let nu := visitUnionPoleMeasure H T mu
  let k := visitExtendKernel (enlargedVisitPoleSet H T) (measurableSet_enlargedVisitPoleSet H T)
    (fun p => f (enlargedVisitPole H T p)) (hf.comp (measurable_enlargedVisitPole H T))
  have hm := enlargedUnionPoleMeasure_map H T mu hmu
  have hb := nested_bind_map nu Subtype.val measurable_subtype_coe k k.measurable
  change mu.bind k = nu.bind f
  rw [← hm]
  apply hb.trans
  apply Measure.bind_congr_right
  apply Filter.Eventually.of_forall
  intro e
  have hp : e.1 ∈ enlargedVisitPoleSet H T :=
    ⟨WithTop.coe_lt_coe.mp e.2.1, e.2.2⟩
  have hi : enlargedVisitPole H T ⟨e.1, hp⟩ = e := Subtype.ext rfl
  change (if ht : e.1 ∈ enlargedVisitPoleSet H T then
    f (enlargedVisitPole H T ⟨e.1, ht⟩) else 0) = f e
  rw [dite_eq_left hp, hi]

/-- The actual physical Green composition is exactly the nested theorem's Green mixture. -/
theorem enlargedGreenKernel_comp_poles {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T):
    enlargedVisitGreenKernel A H T ∘ₘ mu =
      finiteUnionGreenMixture A H T (visitUnionPoleMeasure H T mu) :=
  enlargedExtendKernel_comp_unionPole H T _ (finiteUnionGreen_measurable A H T)
    mu hmu

/-- The actual physical exit composition is exactly the nested theorem's exit mixture. -/
theorem enlargedExitKernel_comp_poles {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T):
    enlargedVisitExitKernel A H T ∘ₘ mu =
      finiteUnionExitMixture A H T (visitUnionPoleMeasure H T mu) :=
  enlargedExtendKernel_comp_unionPole H T _ (finiteUnionExit_measurable A H T)
    mu hmu

/-- Actual physical Green and exit kernels satisfy the nested-strip decomposition. -/
theorem enlargedUnion_nested {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (hsub : H1.carrier ⊆ H2.carrier) (s T : ℝ) (hT : s < T) (mu : Measure Point) [IsFiniteMeasure mu] (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H1 T) (htime : ∀ᵐ p ∂mu, s ≤ p.time):
    let rho :=
  have hlam := A.hlam
  have hLam := A.hLam
(enlargedVisitExitKernel A H1 T ∘ₘ mu).restrict
      (finiteUnionInternalExit H1 H2 s T)
    enlargedVisitGreenKernel A H2 T ∘ₘ mu =
      enlargedVisitGreenKernel A H1 T ∘ₘ mu +
        enlargedVisitGreenKernel A H2 T ∘ₘ rho ∧
    enlargedVisitExitKernel A H2 T ∘ₘ mu =
      (enlargedVisitExitKernel A H1 T ∘ₘ mu).restrict
        (finiteUnionExitSet H2 s T) +
        enlargedVisitExitKernel A H2 T ∘ₘ rho := by
  let nu := visitUnionPoleMeasure H1 T mu
  let rho := (enlargedVisitExitKernel A H1 T ∘ₘ mu).restrict
    (finiteUnionInternalExit H1 H2 s T)
  have hlarge : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H2 T :=
    hmu.mono (fun p hp => ⟨hp.1, hsub hp.2⟩)
  have hrestart : finiteUnionRestartMeasure A H1 H2 s T nu = rho := by
    unfold finiteUnionRestartMeasure rho nu
    rw [enlargedExitKernel_comp_poles A H1 T mu hmu]
  have hrho : ∀ᵐ p ∂rho, p ∈ enlargedVisitPoleSet H2 T := by
    rw [← hrestart]
    exact (finiteUnionRestartMeasure_ae_valid A H1 H2 s T nu).mono
      (fun p hp => ⟨hp.2.1, hp.2.2⟩)
  have htau : finiteUnionRestartPoleMeasure A H1 H2 s T nu =
      visitUnionPoleMeasure H2 T rho := by
    unfold finiteUnionRestartPoleMeasure visitUnionPoleMeasure
    simp_all
  -- A lower-time bound on a physical source survives its subtype pullback.
  -- The genuine nested-strip identities for a finite measure supported in the smaller open strip.
  -- The source's lower-time endpoint is retained in the supported source measure.
  have enlarged_strip_nested : let nu2 := nu.map (finiteUnionNestedPoleInclusion H1 H2 hsub T)
      let tau := finiteUnionRestartPoleMeasure A H1 H2 s T nu
      finiteUnionGreenMixture A H2 T nu2 =
        finiteUnionGreenMixture A H1 T nu +
          finiteUnionGreenMixture A H2 T tau ∧
      finiteUnionExitMixture A H2 T nu2 =
        (finiteUnionExitMixture A H1 T nu).restrict
          (finiteUnionExitSet H2 s T) +
          finiteUnionExitMixture A H2 T tau := by
    let inc := finiteUnionNestedPoleInclusion H1 H2 hsub T
    let k := finiteUnionPointRestartPoles A H1 H2 s T
    have hinc := measurable_finiteUnionNestedPoleInclusion H1 H2 hsub T
    have hk := finiteUnionPointRestartPoles_measurable A H1 H2 s T
    have hG2 := finiteUnionGreen_measurable A H2 T
    have hO1 := finiteUnionExit_measurable A H1 T
    have hO2 := finiteUnionExit_measurable A H2 T
    have hτ := finiteUnionRestartPoleMeasure_disintegration A H1 H2 s T nu
    have hpoint : ∀ᵐ e ∂nu,
        finiteUnionGreen A H2 T (inc e) =
          finiteUnionGreen A H1 T e +
            (k e).bind (finiteUnionGreen A H2 T) ∧
        finiteUnionExit A H2 T (inc e) =
          (finiteUnionExit A H1 T e).restrict
            (finiteUnionExitSet H2 s T) +
              (k e).bind (finiteUnionExit A H2 T) := by
      filter_upwards [(by
          have ht : ∀ᵐ p ∂(visitUnionPoleMeasure H1 T mu).map Subtype.val, s ≤ p.time := by
            rw [enlargedUnionPoleMeasure_map H1 T mu hmu]
            exact htime
          exact ((MeasurableEmbedding.subtype_coe (measurableSet_finiteUnionPole H1 T)).ae_map_iff).mp ht)] with e he
      -- The literal nested union decomposition is valid also at the lower time endpoint.
      have hm : ∀ᵐ p ∂finiteUnionExit A H1 T e,
          p ∈ finiteUnionExitSet H1 s T := by
        rw [ae_iff]
        exact finiteUnionExit_compl_exit A H1 s T e he
      have h := strip_nested_union_point A H1 H2 hsub (s - 1) T e (by linarith)
      have hi : finiteUnionPointRestartPoles A H1 H2 (s - 1) T e =
          finiteUnionPointRestartPoles A H1 H2 s T e := by
        unfold finiteUnionPointRestartPoles
        -- On the prescribed exit, lowering its time origin does not change an internal face.
        have enlarged_internal_restrict_eq : (finiteUnionExit A H1 T e).restrict (finiteUnionInternalExit H1 H2 (s - 1) T) =
              (finiteUnionExit A H1 T e).restrict (finiteUnionInternalExit H1 H2 s T) := by
          apply Measure.restrict_congr_set
          filter_upwards [hm] with p hp
          apply propext
          change (s - 1 < p.time ∧ p.time < T ∧
              p.velocity 0 ∈ frontier H1.carrier ∩ H2.carrier) ↔
            (s < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier H1.carrier ∩ H2.carrier)
          rcases hp with hp | hp
          · grind
          grind
        rw [enlarged_internal_restrict_eq]
      -- On a smaller prescribed exit, lowering time does not change the larger outer face.
      have enlarged_outer_restrict_eq : (finiteUnionExit A H1 T e).restrict (finiteUnionExitSet H2 (s - 1) T) =
            (finiteUnionExit A H1 T e).restrict (finiteUnionExitSet H2 s T) := by
        apply Measure.restrict_congr_set
        filter_upwards [hm] with p hp
        apply propext
        change (p.time = T ∧ p.velocity 0 ∈ closure H2.carrier ∨
            s - 1 < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier H2.carrier) ↔
          (p.time = T ∧ p.velocity 0 ∈ closure H2.carrier ∨
            s < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier H2.carrier)
        rcases hp with hp | hp
        · grind
        grind
      rwa [hi, enlarged_outer_restrict_eq] at h
    exact ⟨(nested_bind_map nu inc hinc _ hG2).trans ((Measure.bind_congr_right (hpoint.mono (fun _ hp => hp.1))).trans ((nested_bind_add nu _ _ (finiteUnionGreen_measurable A H1 T) ((Measure.measurable_bind' hG2).comp hk)).trans
        (congrArg₂ (· + ·) rfl ((Measure.bind_bind hk.aemeasurable hG2.aemeasurable
        ).symm.trans (congrArg (fun τ => τ.bind (finiteUnionGreen A H2 T)) hτ).symm)))), (nested_bind_map nu inc hinc _ hO2).trans ((Measure.bind_congr_right (hpoint.mono (fun _ hp => hp.2))).trans ((nested_bind_add nu _ _
        (nested_measurable_family_restrict _ hO1 _ (measurableSet_finiteUnionExitSet H2 s T))
        ((Measure.measurable_bind' hO2).comp hk)).trans
        (congrArg₂ (· + ·) (nested_bind_restrict nu _ hO1 (finiteUnionExitSet H2 s T)
        (measurableSet_finiteUnionExitSet H2 s T)).symm ((Measure.bind_bind hk.aemeasurable hO2.aemeasurable ).symm.trans (congrArg (fun τ => τ.bind (finiteUnionExit A H2 T)) hτ).symm))))⟩
  have h := enlarged_strip_nested
  dsimp only at h
  -- Mapping smaller source poles into the larger domain is exactly the larger pole pullback.
  have enlargedUnionPoleMeasure_nested_eq : (visitUnionPoleMeasure H1 T mu).map (finiteUnionNestedPoleInclusion H1 H2 hsub T) =
        visitUnionPoleMeasure H2 T mu := by
    apply (MeasurableEmbedding.subtype_coe (measurableSet_finiteUnionPole H2 T)).map_injective
    -- Including source poles into the larger union retains exactly their physical measure.
    have enlargedUnionPoleMeasure_nested_map : ((visitUnionPoleMeasure H1 T mu).map
          (finiteUnionNestedPoleInclusion H1 H2 hsub T)).map Subtype.val = mu := by
      rw [Measure.map_map measurable_subtype_coe
        (measurable_finiteUnionNestedPoleInclusion H1 H2 hsub T)]
      exact enlargedUnionPoleMeasure_map H1 T mu hmu
    exact (enlargedUnionPoleMeasure_nested_map).trans
      (enlargedUnionPoleMeasure_map H2 T mu (hmu.mono (fun p hp => ⟨hp.1, hsub hp.2⟩))).symm
  rw [enlargedUnionPoleMeasure_nested_eq, htau] at h
  rwa [← enlargedGreenKernel_comp_poles A H2 T mu hlarge,
    ← enlargedGreenKernel_comp_poles A H1 T mu hmu,
    ← enlargedGreenKernel_comp_poles A H2 T rho hrho,
    ← enlargedExitKernel_comp_poles A H2 T mu hlarge,
    ← enlargedExitKernel_comp_poles A H1 T mu hmu,
    ← enlargedExitKernel_comp_poles A H2 T rho hrho] at h

/-- The internal boundary is measurable in physical coordinates. -/
theorem measurableSet_visitBoundary (s T : ℝ) (I J : Interval) :
    MeasurableSet (visitBoundary s T I J) := by
  have ht : MeasurableSet {p : Point | p.time ∈ Ioo s T} :=
    isOpen_Ioo.measurableSet.preimage continuous_time.measurable
  have hv : MeasurableSet {p : Point | p.velocity 0 ∈ frontier I.carrier ∩ J.carrier} :=
    (isClosed_frontier.measurableSet.inter isOpen_Ioo.measurableSet).preimage
      ((continuous_apply 0).comp continuous_velocity).measurable
  convert ht.inter hv using 1
  ext p
  simp [visitBoundary, mem_inter_iff, mem_ofPred_eq, mem_Ioo, and_assoc]

/-- The closed entrance interval is strictly inside the open active interval. -/
theorem visitClosedEntrance_subset_active (c : Clock) : closure c.entrance ⊆ c.active := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.entrance, closure_Ioo ho.ne]
  intro v hv
  change c.vbar - 3 * c.r / 4 < v ∧ v < c.vbar + 3 * c.r / 4
  constructor <;> linarith [hv.1, hv.2, c.positive]

/-- Every incoming internal face point is an interior active-domain pole. -/
theorem visitIncomingFace_subset_activePole (c : Clock) (J : Interval) (s T : ℝ) :
    visitBoundary s T (visitEntranceInterval c) J ⊆
      enlargedVisitPoleSet (visitActiveUnion c J) T := by
  intro p hp
  refine ⟨hp.2.1, ?_⟩
  rw [visitActiveUnion_carrier]
  refine ⟨visitClosedEntrance_subset_active c ?_, hp.2.2.2⟩
  have hv := frontier_subset_closure hp.2.2.1
  exact hv

/-- The actual entrance family satisfies the corrected nested theorem's source support. -/
theorem enlargedEntrance_ae_activePole {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (n : ℕ):
    ∀ᵐ p ∂enlargedVisitEntrance A c J s T P n,
      s ≤ p.time ∧ p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T :=
  by
    cases n with
    | zero =>
      change ∀ᵐ p ∂visitInitial P (visitEntranceInterval c)
        (visitBoundary s T (visitEntranceInterval c) J) (enlargedVisitExitKernel A (visitWaitingUnion c J) T),
        s ≤ p.time ∧ p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T
      unfold visitInitial
      split
      · rename_i hi
        apply (ae_dirac_iff ((isClosed_le continuous_const continuous_time).measurableSet.inter
          (measurableSet_enlargedVisitPoleSet _ T))).mpr
        refine ⟨hP.1, hP.2.1, ?_⟩
        rw [visitActiveUnion_carrier]
        exact ⟨visitClosedEntrance_subset_active c hi, hP.2.2⟩
      · exact (ae_restrict_mem
          (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
          (fun _ hp => ⟨hp.1.le, visitIncomingFace_subset_activePole c J s T hp⟩)
    | succ n =>
      exact (ae_restrict_mem
        (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
        (fun _ hp => ⟨hp.1.le, visitIncomingFace_subset_activePole c J s T hp⟩)

/-- Every actual active visit has the genuine outer Green and exit splitting. -/
theorem enlargedEntrance_nested {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (n : ℕ):
    let gamma := enlargedVisitEntrance A c J s T P n
    let beta := enlargedVisitOutgoing A c J s T P n
    enlargedVisitGreenKernel A J.toFiniteUnion T ∘ₘ gamma =
      enlargedVisitGreenKernel A (visitActiveUnion c J) T ∘ₘ gamma +
        enlargedVisitGreenKernel A J.toFiniteUnion T ∘ₘ beta ∧
    enlargedVisitExitKernel A J.toFiniteUnion T ∘ₘ gamma =
      (enlargedVisitExitKernel A (visitActiveUnion c J) T ∘ₘ gamma).restrict
        (finiteUnionExitSet J.toFiniteUnion s T) +
        enlargedVisitExitKernel A J.toFiniteUnion T ∘ₘ beta := by
  have hsub : (visitActiveUnion c J).carrier ⊆ J.toFiniteUnion.carrier := by
    rw [visitActiveUnion_carrier, Interval.toFiniteUnion_carrier]
    exact inter_subset_right
  simpa [visitActive_internalExit, enlargedVisitOutgoing, visitBeta,
    enlargedVisitEntrance] using enlargedUnion_nested A (visitActiveUnion c J) J.toFiniteUnion
    hsub s T hT (enlargedVisitEntrance A c J s T P n)
    ((enlargedEntrance_ae_activePole A c J s T P hP n).mono
      (fun _ hp => hp.2))
    ((enlargedEntrance_ae_activePole A c J s T P hP n).mono
      (fun _ hp => hp.1))

/-- The pair representation contains precisely its two interval carriers. -/
theorem visitPairUnion_carrier (L R : Interval) (hd : Disjoint L.carrier R.carrier) :
    (visitPairUnion L R hd).carrier = L.carrier ∪ R.carrier := by
  ext v
  simp only [FiniteIntervalUnion.carrier, visitPairUnion]
  simp

/-- Literal scalar carriers of the two waiting pieces. -/
theorem visitWaitingUnion_components (c : Clock) (J : Interval) :
    (visitWaitingUnion c J).carrier =
      Ioo J.lo (min J.hi (c.vbar - c.r / 2)) ∪
        Ioo (max J.lo (c.vbar + c.r / 2)) J.hi := by
  unfold visitWaitingUnion
  split
  · split
    · rw [visitPairUnion_carrier]
      rfl
    · rename_i hr
      rw [Interval.toFiniteUnion_carrier, Ioo_eq_empty_of_le (not_lt.mp hr), union_empty]
      rfl
  · rename_i hl
    rw [visitIntervalUnion_carrier, Ioo_eq_empty_of_le (not_lt.mp hl), empty_union]

/-- The waiting carrier is precisely the outer interval minus the closed entrance interval. -/
theorem visitWaitingUnion_carrier (c : Clock) (J : Interval) :
    (visitWaitingUnion c J).carrier = J.carrier \ closure c.entrance := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [visitWaitingUnion_components, Clock.entrance, closure_Ioo ho.ne]
  ext v
  simp only [Interval.carrier, mem_union, mem_Ioo, lt_min_iff, max_lt_iff,
    Set.mem_sdiff, mem_Icc, not_and_or, not_le]
  tauto

/-- The closed entrance interval has exactly the frontier of its open interior. -/
theorem visitClosedEntrance_frontier (c : Clock) :
    frontier (closure c.entrance) = frontier c.entrance := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.entrance, closure_Ioo ho.ne, frontier_Icc ho.le, frontier_Ioo ho]

/-- The possibly disconnected waiting union has precisely the incoming internal face. -/
theorem visitWaiting_internalExit (c : Clock) (J : Interval) (s T : ℝ) :
    finiteUnionInternalExit (visitWaitingUnion c J) J.toFiniteUnion s T =
      visitBoundary s T (visitEntranceInterval c) J := by
  unfold finiteUnionInternalExit visitBoundary
  rw [visitWaitingUnion_carrier, Interval.toFiniteUnion_carrier]
  have he : J.carrier \ closure c.entrance = (closure c.entrance)ᶜ ∩ J.carrier := by
    ext v
    simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
    exact and_comm
  rw [he, frontier_inter_open_inter (show IsOpen J.carrier from isOpen_Ioo), frontier_compl,
    visitClosedEntrance_frontier]
  rfl

/-- Every outgoing internal face point is an interior waiting-domain pole. -/
theorem visitOutgoingFace_subset_waitingPole (c : Clock) (J : Interval) (s T : ℝ) :
    visitBoundary s T (visitActiveInterval c) J ⊆
      enlargedVisitPoleSet (visitWaitingUnion c J) T := by
  intro p hp
  refine ⟨hp.2.1, ?_⟩
  rw [visitWaitingUnion_carrier]
  refine ⟨hp.2.2.2, ?_⟩
  intro hv
  -- The active endpoints lie outside the closed entrance interval.
  have visitActiveFrontier_disjoint_closedEntrance : Disjoint (frontier c.active) (closure c.entrance) := by
    have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by linarith [c.positive]
    have hi : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
    rw [Clock.active, frontier_Ioo ho, Clock.entrance, closure_Ioo hi.ne]
    apply Set.disjoint_left.mpr
    intro v hv hw
    rcases hv with hv | hv
    · have he : v = c.vbar - 3 * c.r / 4 := hv
      linarith [hw.1, c.positive]
    · have he : v = c.vbar + 3 * c.r / 4 := hv
      linarith [hw.2, c.positive]
  exact Set.disjoint_left.mp (visitActiveFrontier_disjoint_closedEntrance) hp.2.2.1 hv

/-- The actual outgoing family satisfies the corrected nested theorem's source support. -/
theorem enlargedOutgoing_ae_waitingPole {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (n : ℕ):
    ∀ᵐ p ∂enlargedVisitOutgoing A c J s T P n,
      s ≤ p.time ∧ p ∈ enlargedVisitPoleSet (visitWaitingUnion c J) T :=
  (ae_restrict_mem (measurableSet_visitBoundary s T (visitActiveInterval c) J)).mono
      (fun _ hp => ⟨hp.1.le, visitOutgoingFace_subset_waitingPole c J s T hp⟩)

/-- Every actual waiting visit has the genuine outer Green and exit splitting. -/
theorem enlargedOutgoing_nested {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point) (n : ℕ):
    let beta := enlargedVisitOutgoing A c J s T P n
    let gamma := enlargedVisitEntrance A c J s T P (n + 1)
    enlargedVisitGreenKernel A J.toFiniteUnion T ∘ₘ beta =
      enlargedVisitGreenKernel A (visitWaitingUnion c J) T ∘ₘ beta +
        enlargedVisitGreenKernel A J.toFiniteUnion T ∘ₘ gamma ∧
    enlargedVisitExitKernel A J.toFiniteUnion T ∘ₘ beta =
      (enlargedVisitExitKernel A (visitWaitingUnion c J) T ∘ₘ beta).restrict
        (finiteUnionExitSet J.toFiniteUnion s T) +
        enlargedVisitExitKernel A J.toFiniteUnion T ∘ₘ gamma := by
  have hsub : (visitWaitingUnion c J).carrier ⊆ J.toFiniteUnion.carrier := by
    rw [visitWaitingUnion_carrier, Interval.toFiniteUnion_carrier]
    exact sdiff_subset
  simpa [visitWaiting_internalExit, enlargedVisitEntrance, visitGamma,
    enlargedVisitOutgoing, visitBeta] using enlargedUnion_nested A (visitWaitingUnion c J) J.toFiniteUnion
    hsub s T hT (enlargedVisitOutgoing A c J s T P n)
    ((enlargedOutgoing_ae_waitingPole A c J s T P n).mono
      (fun _ hp => hp.2))
    ((enlargedOutgoing_ae_waitingPole A c J s T P n).mono
      (fun _ hp => hp.1))

/-- Composing any physical kernel with a point mass evaluates that kernel. -/
theorem visitKernel_comp_dirac (k : Kernel Point Point) (P : Point) :
    k ∘ₘ Measure.dirac P = k P := Measure.dirac_bind k.measurable P

/-- The actual initial visit satisfies both outer Green and exit decompositions. -/
theorem enlargedInitial_nested {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier):
    let gamma := enlargedVisitEntrance A c J s T P 0
    let GW := enlargedVisitGreenKernel A (visitWaitingUnion c J) T
    let EW := enlargedVisitExitKernel A (visitWaitingUnion c J) T
    enlargedVisitGreenKernel A J.toFiniteUnion T P =
      visitInitialGreen P (visitEntranceInterval c) GW +
        enlargedVisitGreenKernel A J.toFiniteUnion T ∘ₘ gamma ∧
    enlargedVisitExitKernel A J.toFiniteUnion T P =
      visitInitialExit P (visitEntranceInterval c) (finiteUnionExitSet J.toFiniteUnion s T) EW +
        enlargedVisitExitKernel A J.toFiniteUnion T ∘ₘ gamma := by
  classical
  by_cases hi : P.velocity 0 ∈ closure (visitEntranceInterval c).carrier
  · simp [enlargedVisitEntrance, visitGamma, visitInitial, visitInitialGreen,
      visitInitialExit, ite_eq_left hi, visitKernel_comp_dirac, and_self]
  · have hsub : (visitWaitingUnion c J).carrier ⊆ J.toFiniteUnion.carrier := by
      rw [visitWaitingUnion_carrier, Interval.toFiniteUnion_carrier]
      exact sdiff_subset
    have hpw : P ∈ enlargedVisitPoleSet (visitWaitingUnion c J) T := by
      refine ⟨hP.2.1, ?_⟩
      rw [visitWaitingUnion_carrier]
      aesop
    simpa [visitWaiting_internalExit, visitKernel_comp_dirac, enlargedVisitEntrance,
      visitGamma, visitInitial, visitInitialGreen, visitInitialExit, ite_eq_right hi] using enlargedUnion_nested A (visitWaitingUnion c J) J.toFiniteUnion
      hsub s T hT (Measure.dirac P) ((ae_dirac_iff (measurableSet_enlargedVisitPoleSet _ T)).mpr hpw)
      ((ae_dirac_iff (isClosed_le continuous_const continuous_time).measurableSet).mpr hP.1)

/-- The actual Green kernels satisfy the source's finite alternating identity. -/
theorem enlargedAlternating_green {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ):
    let GA := enlargedVisitGreenKernel A (visitActiveUnion c J) T
    let GW := enlargedVisitGreenKernel A (visitWaitingUnion c J) T
    let GO := enlargedVisitGreenKernel A J.toFiniteUnion T
    let gamma := enlargedVisitEntrance A c J s T P
    let beta := enlargedVisitOutgoing A c J s T P
    GO P = visitInitialGreen P (visitEntranceInterval c) GW +
      ∑ n ∈ Finset.range N, (GA ∘ₘ gamma n + GW ∘ₘ beta n) + GO ∘ₘ gamma N := by
  apply alternating_green_of_nested_splitting
  · exact (enlargedInitial_nested A c J s T hT P hP).1
  · intro n
    exact (enlargedEntrance_nested A c J s T hT P hP n).1
  · intro n
    exact (enlargedOutgoing_nested A c J s T hT P n).1

/-- The core lies in the closed entrance interval. -/
theorem visitCore_subset_closedEntrance (c : Clock) : c.core ⊆ closure c.entrance := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.entrance, closure_Ioo ho.ne]
  intro v hv
  constructor <;> linarith [hv.1, hv.2]

/-- The actual waiting union is disjoint from the core. -/
theorem visitWaiting_disjoint_core (c : Clock) (J : Interval) :
    Disjoint (visitWaitingUnion c J).carrier c.core := by
  rw [visitWaitingUnion_carrier]
  exact Set.disjoint_left.mpr fun v hv hc => hv.2 (visitCore_subset_closedEntrance c hc)

/-- Actual componentwise Green measures are supported in the union's velocity carrier. -/
theorem visitUnionGreen_ae_velocity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) (p : FiniteUnionPole H T):
    ∀ᵐ q ∂finiteUnionGreen A H T p, q.velocity 0 ∈ H.carrier := (stripGreenOfKernel_ae_mem_stripPast
    (H.component (finiteUnionPoleIndex H T p)) _ T (finiteUnionComponentPole H T p)).mono
      (fun _ hq => H.component_subset _ hq.2)

/-- Every actual waiting Green kernel gives zero occupation to the core. -/
theorem enlargedWaitingGreenKernel_core_zero {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (p : Point):
    enlargedVisitGreenKernel A (visitWaitingUnion c J) T p
      {q | q.velocity 0 ∈ c.core} = 0 := by
  classical
  change (if hp : p ∈ enlargedVisitPoleSet (visitWaitingUnion c J) T then
    finiteUnionGreen A (visitWaitingUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩) else 0) {q | q.velocity 0 ∈ c.core} = 0
  split
  · rename_i hp
    apply le_antisymm _ zero_le
    apply (measure_mono (show {q : Point | q.velocity 0 ∈ c.core} ⊆
        {q | q.velocity 0 ∉ (visitWaitingUnion c J).carrier} from
      fun _ hc hv => Set.disjoint_left.mp (visitWaiting_disjoint_core c J) hv hc)).trans_eq (ae_iff.mp (visitUnionGreen_ae_velocity A (visitWaitingUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩)))
  · rfl

/-- Finite positive decompositions become an exact measure sum when remainder mass vanishes. -/
theorem measure_eq_sum_of_remainder_mass_tendsto_zero (mu : Measure Point)
    (piece remainder : ℕ → Measure Point)
    (hsplit : ∀ N, mu = ∑ n ∈ Finset.range N, piece n + remainder N)
    (hr : Tendsto (fun N => remainder N univ) atTop (𝓝 0)) :
    mu = Measure.sum piece := by
  ext B hB
  have hrB : Tendsto (fun N => remainder N B) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => zero_le) (fun _ => measure_mono (subset_univ B))
  have hsum := (ENNReal.tendsto_nat_tsum (fun n => piece n B)).add hrB
  have he (N : ℕ) : mu B = (∑ n ∈ Finset.range N, piece n B) + remainder N B := by
    rw [hsplit N, Measure.add_apply, Measure.finsetSum_apply]
  have hc : Tendsto (fun _N : ℕ => mu B) atTop (𝓝 ((∑' n, piece n B) + 0)) :=
    hsum.congr (fun N => (he N).symm)
  rw [Measure.sum_apply _ hB]
  simpa only [add_zero] using tendsto_nhds_unique tendsto_const_nhds hc

/-- Restriction distributes over every finite measure sum. -/
theorem visit_restrict_finset_sum (mu : ℕ → Measure Point) (N : ℕ) (B : Set Point) :
    (∑ n ∈ Finset.range N, mu n).restrict B = ∑ n ∈ Finset.range N, (mu n).restrict B :=
  map_sum (Measure.restrictₗ B) mu (Finset.range N)

/-- The total mass of kernel images tends to zero along a summable sequence of measures. -/
theorem comp_mass_tendsto_zero (κ : Kernel Point Point) [IsFiniteKernel κ] (mu : ℕ → Measure Point)
    [IsFiniteMeasure (Measure.sum mu)] : Tendsto (fun n => (κ ∘ₘ mu n) univ) atTop (𝓝 0) := by
  have hz : Tendsto (fun n => mu n univ) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top (by
      rw [← Measure.sum_apply _ MeasurableSet.univ]; exact measure_ne_top _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hz (.inr κ.bound_ne_top)) (fun _ => zero_le) fun n => ?_
  rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
  exact (lintegral_mono fun p => κ.measure_le_bound p univ).trans_eq (lintegral_const _)

/-- Every canonical entrance lies between the initial time and the horizon. -/
theorem enlargedVisitEntrance_ae_support {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (hs : s ≤ P.time) (hT : P.time < T) (n : ℕ):
    ∀ᵐ p ∂enlargedVisitEntrance A c J s T P n,
      s ≤ p.time ∧ p.time < T ∧ p.velocity 0 ∈ closure c.entrance := by
  have hlam := A.hlam
  have hLam := A.hLam
  cases n with
  | zero =>
    unfold enlargedVisitEntrance visitGamma visitInitial
    split
    · aesop
    · exact (ae_restrict_mem
        (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
          (fun _ hp => ⟨hp.1.le, hp.2.1, frontier_subset_closure hp.2.2.1⟩)
  | succ n =>
    exact (ae_restrict_mem
      (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
        (fun _ hp => ⟨hp.1.le, hp.2.1, frontier_subset_closure hp.2.2.1⟩)

/-- The actual outer core occupation is exactly the sum of its active visit occupations. -/
theorem enlargedOuterGreen_core_identity_of_finite_count {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) [IsFiniteMeasure (enlargedVisitStarts A c J s T P)]:
    (enlargedVisitGreenKernel A J.toFiniteUnion T P).restrict
      {q | q.velocity 0 ∈ c.core} =
    Measure.sum (fun n => (enlargedVisitGreenKernel A (visitActiveUnion c J)
      T ∘ₘ enlargedVisitEntrance A c J s T P n).restrict
        {q | q.velocity 0 ∈ c.core}) := by
  let C : Set Point := {q | q.velocity 0 ∈ c.core}
  let GA := enlargedVisitGreenKernel A (visitActiveUnion c J) T
  let GW := enlargedVisitGreenKernel A (visitWaitingUnion c J) T
  let GO := enlargedVisitGreenKernel A J.toFiniteUnion T
  let gamma := enlargedVisitEntrance A c J s T P
  let beta := enlargedVisitOutgoing A c J s T P
  have hi : (visitInitialGreen P (visitEntranceInterval c) GW).restrict C = 0 := by
    classical
    unfold visitInitialGreen
    split
    · simp
    · exact Measure.restrict_eq_zero.mpr
        (enlargedWaitingGreenKernel_core_zero A c J T P)
  -- Integrating any starting measure against the actual waiting kernel still avoids the core.
  have hw (n : ℕ) : (GW ∘ₘ beta n).restrict C = 0 :=
    Measure.restrict_eq_zero.mpr
      ((by
          have hC : MeasurableSet {q : Point | q.velocity 0 ∈ c.core} :=
            isClosed_Icc.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
          rw [Measure.bind_apply hC (Kernel.aemeasurable _)]
          simp [enlargedWaitingGreenKernel_core_zero, lintegral_zero] : (enlargedVisitGreenKernel A (visitWaitingUnion c J) T ∘ₘ (beta n))
              {q | q.velocity 0 ∈ c.core} = 0))
  apply measure_eq_sum_of_remainder_mass_tendsto_zero _ _
    (fun n => (GO ∘ₘ gamma n).restrict C)
  · intro N
    have h := congrArg (fun m => m.restrict C)
      (enlargedAlternating_green A c J s T hT P hP N)
    change (GO P).restrict C =
      (visitInitialGreen P (visitEntranceInterval c) GW +
        ∑ n ∈ Finset.range N, (GA ∘ₘ gamma n + GW ∘ₘ beta n) + GO ∘ₘ gamma N).restrict C at h
    simpa [Measure.restrict_add, visit_restrict_finset_sum, hi, hw,
      add_zero, zero_add] using h
  · have : IsFiniteMeasure (Measure.sum (enlargedVisitEntrance A c J s T P)) := by assumption
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (comp_mass_tendsto_zero (enlargedVisitGreenKernel A J.toFiniteUnion T) _)
      (fun _ => zero_le) (fun n => Measure.restrict_le_self univ)

/-- Each actual clipped active Green kernel is bounded by the full all-time active-strip kernel. -/
theorem enlargedActiveGreenKernel_le_allTime {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (p : Point):
    enlargedVisitGreenKernel A (visitActiveUnion c J) T p ≤
      enlargedActiveGreenKernel A c p := by
  classical
  by_cases hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T
  · have hv :=
      ((visitActiveUnion_carrier c J).le hp.2).1
    let H := visitActiveUnion c J
    let e := enlargedVisitPole H T ⟨p, hp⟩
    let i := finiteUnionPoleIndex H T e
    have h := stripGreen_mono A (H.component i) (visitActiveInterval c)
      (fun v hv' => ((visitActiveUnion_carrier c J).le (H.component_subset i hv')).1) T ⊤ le_top (finiteUnionComponentPole H T e)
    change (if ht : p ∈ enlargedVisitPoleSet H T then
      finiteUnionGreen A H T (enlargedVisitPole H T ⟨p, ht⟩) else 0) ≤
        (if ht : p.velocity 0 ∈ c.active then
          stripGreen A (visitActiveInterval c) ⊤
            (densityClockPole c p ht) else 0)
    aesop
  · change (if ht : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then _ else 0) ≤ _
    rw [dite_eq_right hp]
    intro B
    exact zero_le

/-- The genuine active Green mixture is bounded by its all-time active-strip extension. -/
theorem enlargedActiveGreenMixture_le_allTime {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (mu : Measure Point):
    enlargedVisitGreenKernel A (visitActiveUnion c J) T ∘ₘ mu ≤
      enlargedActiveGreen A c mu := by
  unfold enlargedActiveGreen
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.bind_apply hB (Kernel.aemeasurable _)]
  exact lintegral_mono (fun p => enlargedActiveGreenKernel_le_allTime A c J T p B)

end KineticAleksandrovChallenge
