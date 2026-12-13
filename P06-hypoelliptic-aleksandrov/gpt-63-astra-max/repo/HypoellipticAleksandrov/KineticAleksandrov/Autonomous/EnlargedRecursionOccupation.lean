module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ActiveTerminalDominationPotential

/-! # Nested union identities retaining a pole at the lower observation time -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov

section
variable (H1 H2 : FiniteIntervalUnion) (s T : ℝ) (mu : Measure Point)
  (hmu : ∀ᵐ p ∂mu, p ∈ finiteUnionExitSet H1 s T)
include hmu

/-- On the prescribed exit, lowering its time origin does not change an internal face. -/
theorem enlarged_internal_restrict_eq :
    mu.restrict (finiteUnionInternalExit H1 H2 (s - 1) T) =
      mu.restrict (finiteUnionInternalExit H1 H2 s T) := by
  apply Measure.restrict_congr_set
  filter_upwards [hmu] with p hp
  apply propext
  change s - 1 < p.time ∧ p.time < T ∧
      p.velocity 0 ∈ frontier H1.carrier ∩ H2.carrier ↔
    s < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier H1.carrier ∩ H2.carrier
  rcases hp with hp | hp
  · rw [hp.1]
    simp
  · grind

/-- On a smaller prescribed exit, lowering time does not change the larger outer face. -/
theorem enlarged_outer_restrict_eq :
    mu.restrict (finiteUnionExitSet H2 (s - 1) T) =
      mu.restrict (finiteUnionExitSet H2 s T) := by
  apply Measure.restrict_congr_set
  filter_upwards [hmu] with p hp
  apply propext
  change p.time = T ∧ p.velocity 0 ∈ closure H2.carrier ∨
      s - 1 < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier H2.carrier ↔
    p.time = T ∧ p.velocity 0 ∈ closure H2.carrier ∨
      s < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier H2.carrier
  rcases hp with hp | hp
  · rw [hp.1]
    simp
  · grind

end

/-! # The literal nested finite-union Green and exit decomposition for finite sources -/

open ProbabilityTheory

/-! # Physical nested-strip identities for the actual visit kernels -/

/-- A lower-time bound on a physical source survives its subtype pullback. -/
theorem enlargedUnionPoleMeasure_ae_time_ge H s T
    mu (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T)
    (htime : ∀ᵐ p ∂mu, s ≤ p.time) :
    ∀ᵐ e ∂visitUnionPoleMeasure H T mu, s ≤ e.1.time := by
  have ht := htime
  rw [← enlargedUnionPoleMeasure_map H T mu hmu] at ht
  exact ((MeasurableEmbedding.subtype_coe (measurableSet_finiteUnionPole H T)).ae_map_iff).mp ht

/-- Actual physical Green and exit kernels satisfy the nested-strip decomposition. -/
theorem enlargedUnion_nested
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) (s T : ℝ) (hT : s < T)
    (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H1 T)
    (htime : ∀ᵐ p ∂mu, s ≤ p.time) :
    let rho := (enlargedVisitExitKernel hlam hLam A H1 T ∘ₘ mu).restrict
      (finiteUnionInternalExit H1 H2 s T)
    enlargedVisitGreenKernel hlam hLam A H2 T ∘ₘ mu =
      enlargedVisitGreenKernel hlam hLam A H1 T ∘ₘ mu +
        enlargedVisitGreenKernel hlam hLam A H2 T ∘ₘ rho ∧
    enlargedVisitExitKernel hlam hLam A H2 T ∘ₘ mu =
      (enlargedVisitExitKernel hlam hLam A H1 T ∘ₘ mu).restrict
        (finiteUnionExitSet H2 s T) +
        enlargedVisitExitKernel hlam hLam A H2 T ∘ₘ rho := by
  let nu := visitUnionPoleMeasure H1 T mu
  let rho := (enlargedVisitExitKernel hlam hLam A H1 T ∘ₘ mu).restrict
    (finiteUnionInternalExit H1 H2 s T)
  have hlarge : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H2 T :=
    hmu.mono (fun p hp => ⟨hp.1, hsub hp.2⟩)
  have hrestart : finiteUnionRestartMeasure hlam hLam A H1 H2 s T nu = rho := by
    unfold finiteUnionRestartMeasure rho nu
    rw [enlargedExitKernel_comp_poles hlam hLam A H1 T mu hmu]
  have hrho : ∀ᵐ p ∂rho, p ∈ enlargedVisitPoleSet H2 T := by
    rw [← hrestart]
    exact (finiteUnionRestartMeasure_ae_valid hlam hLam A H1 H2 s T nu).mono
      (fun p hp => ⟨hp.2.1, hp.2.2⟩)
  have htau : finiteUnionRestartPoleMeasure hlam hLam A H1 H2 s T nu =
      visitUnionPoleMeasure H2 T rho := by
    unfold finiteUnionRestartPoleMeasure visitUnionPoleMeasure
    rw [hrestart]
  have h :
    let nu2 := nu.map (finiteUnionNestedPoleInclusion H1 H2 hsub T)
    let tau := finiteUnionRestartPoleMeasure hlam hLam A H1 H2 s T nu
    finiteUnionGreenMixture hlam hLam A H2 T nu2 =
      finiteUnionGreenMixture hlam hLam A H1 T nu +
        finiteUnionGreenMixture hlam hLam A H2 T tau ∧
    finiteUnionExitMixture hlam hLam A H2 T nu2 =
      (finiteUnionExitMixture hlam hLam A H1 T nu).restrict
        (finiteUnionExitSet H2 s T) +
        finiteUnionExitMixture hlam hLam A H2 T tau := by
    let inc := finiteUnionNestedPoleInclusion H1 H2 hsub T
    let k := finiteUnionPointRestartPoles hlam hLam A H1 H2 s T
    have hinc := measurable_finiteUnionNestedPoleInclusion H1 H2 hsub T
    have hk := finiteUnionPointRestartPoles_measurable
      hlam hLam A H1 H2 s T
    have hG2 := finiteUnionGreen_measurable hlam hLam A H2 T
    have hO1 := finiteUnionExit_measurable hlam hLam A H1 T
    have hO2 := finiteUnionExit_measurable hlam hLam A H2 T
    have hτ := finiteUnionRestartPoleMeasure_disintegration
      hlam hLam A H1 H2 s T nu
    have hpoint : ∀ᵐ e ∂nu,
        finiteUnionGreen hlam hLam A H2 T (inc e) =
          finiteUnionGreen hlam hLam A H1 T e +
            (k e).bind (finiteUnionGreen hlam hLam A H2 T) ∧
        finiteUnionExit hlam hLam A H2 T (inc e) =
          (finiteUnionExit hlam hLam A H1 T e).restrict
            (finiteUnionExitSet H2 s T) +
              (k e).bind (finiteUnionExit hlam hLam A H2 T) := by
      filter_upwards [enlargedUnionPoleMeasure_ae_time_ge H1 s T mu hmu htime] with e he
      have hm := finiteUnionExit_compl_exit hlam hLam A H1 s T e he
      have h := strip_nested_union_point hlam hLam A H1 H2 hsub (s - 1) T e (by linarith)
      have hi : finiteUnionPointRestartPoles hlam hLam A H1 H2 (s - 1) T e =
          finiteUnionPointRestartPoles hlam hLam A H1 H2 s T e := by
        unfold finiteUnionPointRestartPoles
        rw [enlarged_internal_restrict_eq H1 H2 s T _ hm]
      rw [hi, enlarged_outer_restrict_eq H1 H2 s T _ hm] at h
      exact h
    constructor
    · exact (nested_bind_map nu inc hinc _ hG2).trans ((Measure.bind_congr_right (hpoint.mono (fun _ hp => hp.1))).trans ((nested_bind_add nu _ _
        (finiteUnionGreen_measurable hlam hLam A H1 T) ((Measure.measurable_bind' hG2).comp hk)).trans
        (congrArg₂ (· + ·) rfl ((Measure.bind_bind hk.aemeasurable hG2.aemeasurable
          (m := nu)).symm.trans
          (congrArg (·.bind (finiteUnionGreen hlam hLam A H2 T)) hτ).symm))))
    · exact (nested_bind_map nu inc hinc _ hO2).trans ((Measure.bind_congr_right (hpoint.mono (fun _ hp => hp.2))).trans ((nested_bind_add nu _ _
        (nested_measurable_family_restrict _ hO1 _ (measurableSet_finiteUnionExitSet H2 s T))
        ((Measure.measurable_bind' hO2).comp hk)).trans
        (congrArg₂ (· + ·) (nested_bind_restrict nu _ hO1 (finiteUnionExitSet H2 s T)
          (measurableSet_finiteUnionExitSet H2 s T)).symm ((Measure.bind_bind hk.aemeasurable hO2.aemeasurable (m := nu)).symm.trans
          (congrArg (·.bind (finiteUnionExit hlam hLam A H2 T)) hτ).symm))))
  dsimp only at h
  rw [show (visitUnionPoleMeasure H1 T mu).map (finiteUnionNestedPoleInclusion H1 H2 hsub T) = visitUnionPoleMeasure H2 T mu from by
      apply (MeasurableEmbedding.subtype_coe (measurableSet_finiteUnionPole H2 T)).map_injective
      exact (show ((visitUnionPoleMeasure H1 T mu).map (finiteUnionNestedPoleInclusion H1 H2 hsub T)).map Subtype.val = mu from by
          rw [Measure.map_map measurable_subtype_coe
            (measurable_finiteUnionNestedPoleInclusion H1 H2 hsub T)]
          exact enlargedUnionPoleMeasure_map H1 T mu hmu).trans
        (enlargedUnionPoleMeasure_map H2 T mu (hmu.mono (fun p hp => ⟨hp.1, hsub hp.2⟩))).symm, htau] at h
  rw [← enlargedGreenKernel_comp_poles hlam hLam A H2 T mu hlarge,
    ← enlargedGreenKernel_comp_poles hlam hLam A H1 T mu hmu,
    ← enlargedGreenKernel_comp_poles hlam hLam A H2 T rho hrho,
    ← enlargedExitKernel_comp_poles hlam hLam A H2 T mu hlarge,
    ← enlargedExitKernel_comp_poles hlam hLam A H1 T mu hmu,
    ← enlargedExitKernel_comp_poles hlam hLam A H2 T rho hrho] at h
  exact h

/-! # Unconditional active and waiting steps of the physical visit recursion -/

/-- Every actual active visit has the genuine outer Green and exit splitting. -/
theorem enlargedEntrance_nested
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T (hT : s < T)
    P (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) n :
    let gamma := enlargedVisitEntrance hlam hLam A c J s T P n
    let beta := enlargedVisitOutgoing hlam hLam A c J s T P n
    enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T ∘ₘ gamma =
      enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ gamma +
        enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T ∘ₘ beta ∧
    enlargedVisitExitKernel hlam hLam A J.toFiniteUnion T ∘ₘ gamma =
      (enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ gamma).restrict
        (finiteUnionExitSet J.toFiniteUnion s T) +
        enlargedVisitExitKernel hlam hLam A J.toFiniteUnion T ∘ₘ beta := by
  have h := enlargedUnion_nested hlam hLam A (visitActiveUnion c J) J.toFiniteUnion
    (by
      rw [visitActiveUnion_carrier, Interval.toFiniteUnion_carrier]
      exact inter_subset_right) s T hT (enlargedVisitEntrance hlam hLam A c J s T P n)
    ((enlargedEntrance_ae_activePole hlam hLam A c J s T P hP n).mono
      (fun _ hp => hp.2))
    ((enlargedEntrance_ae_activePole hlam hLam A c J s T P hP n).mono
      (fun _ hp => hp.1))
  simpa [visitActive_internalExit, enlargedVisitOutgoing, visitBeta, enlargedVisitEntrance] using h

/-- Every actual waiting visit has the genuine outer Green and exit splitting. -/
theorem enlargedOutgoing_nested
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T (hT : s < T)
    P n :
    let beta := enlargedVisitOutgoing hlam hLam A c J s T P n
    let gamma := enlargedVisitEntrance hlam hLam A c J s T P (n + 1)
    enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T ∘ₘ beta =
      enlargedVisitGreenKernel hlam hLam A (visitWaitingUnion c J) T ∘ₘ beta +
        enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T ∘ₘ gamma ∧
    enlargedVisitExitKernel hlam hLam A J.toFiniteUnion T ∘ₘ beta =
      (enlargedVisitExitKernel hlam hLam A (visitWaitingUnion c J) T ∘ₘ beta).restrict
        (finiteUnionExitSet J.toFiniteUnion s T) +
        enlargedVisitExitKernel hlam hLam A J.toFiniteUnion T ∘ₘ gamma := by
  have h := enlargedUnion_nested hlam hLam A (visitWaitingUnion c J) J.toFiniteUnion
    (by
      rw [visitWaitingUnion_carrier, Interval.toFiniteUnion_carrier]
      exact sdiff_subset) s T hT (enlargedVisitOutgoing hlam hLam A c J s T P n)
    ((enlargedOutgoing_ae_waitingPole hlam hLam A c J s T P n).mono
      (fun _ hp => hp.2))
    ((enlargedOutgoing_ae_waitingPole hlam hLam A c J s T P n).mono
      (fun _ hp => hp.1))
  simpa [visitWaiting_internalExit, enlargedVisitEntrance, visitGamma, enlargedVisitOutgoing,
    visitBeta] using h

/-! # The initial waiting split for the actual physical visit recursion -/

/-- The actual initial visit satisfies both outer Green and exit decompositions. -/
theorem enlargedInitial_nested
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T (hT : s < T)
    P (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) :
    let gamma := enlargedVisitEntrance hlam hLam A c J s T P 0
    let GW := enlargedVisitGreenKernel hlam hLam A (visitWaitingUnion c J) T
    let EW := enlargedVisitExitKernel hlam hLam A (visitWaitingUnion c J) T
    enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T P =
      visitInitialGreen P (visitEntranceInterval c) GW +
        enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T ∘ₘ gamma ∧
    enlargedVisitExitKernel hlam hLam A J.toFiniteUnion T P =
      visitInitialExit P (visitEntranceInterval c) (finiteUnionExitSet J.toFiniteUnion s T) EW +
        enlargedVisitExitKernel hlam hLam A J.toFiniteUnion T ∘ₘ gamma := by
  classical
  by_cases hi : P.velocity 0 ∈ closure (visitEntranceInterval c).carrier
  · simp only [enlargedVisitEntrance, visitGamma, visitInitial, visitInitialGreen,
      visitInitialExit, ite_eq_left hi, visitKernel_comp_dirac, zero_add, and_self]
  · have h := enlargedUnion_nested hlam hLam A (visitWaitingUnion c J) J.toFiniteUnion
      (by
        rw [visitWaitingUnion_carrier, Interval.toFiniteUnion_carrier]
        exact sdiff_subset) s T hT (Measure.dirac P) ((ae_dirac_iff (measurableSet_enlargedVisitPoleSet _ T)).mpr (by
        refine ⟨hP.2.1, ?_⟩
        rw [visitWaitingUnion_carrier]
        exact ⟨hP.2.2, hi⟩))
      ((ae_dirac_iff (isClosed_le continuous_const continuous_time).measurableSet).mpr hP.1)
    simpa [visitWaiting_internalExit, visitKernel_comp_dirac, enlargedVisitEntrance, visitGamma,
      visitInitial, visitInitialGreen, visitInitialExit, ite_eq_right hi] using h

/-! # Unconditional finite alternating Green and exit identities -/

/-- The actual Green kernels satisfy the source's finite alternating identity. -/
theorem enlargedAlternating_green
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) N :
    let GA := enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) T
    let GW := enlargedVisitGreenKernel hlam hLam A (visitWaitingUnion c J) T
    let GO := enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T
    let gamma := enlargedVisitEntrance hlam hLam A c J s T P
    let beta := enlargedVisitOutgoing hlam hLam A c J s T P
    GO P = visitInitialGreen P (visitEntranceInterval c) GW +
      ∑ n ∈ Finset.range N, (GA ∘ₘ gamma n + GW ∘ₘ beta n) + GO ∘ₘ gamma N := by
  apply alternating_green_of_nested_splitting
  · exact (enlargedInitial_nested hlam hLam A c J s T hT P hP).1
  · intro n
    exact (enlargedEntrance_nested hlam hLam A c J s T hT P hP n).1
  · intro n
    exact (enlargedOutgoing_nested hlam hLam A c J s T hT P n).1

/-! # Active occupations and outer exits in the finite alternating decomposition

The lower observation endpoint is included in the canonical enlarged recursion.
-/

/-- Literal finite-piece active domination in the source open physical observation strip. -/
theorem enlarged_piece_domination
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T P
    (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) N :
    let gamma := enlargedVisitEntrance hlam hLam A c J s T P
    let GA := enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) T
    let EA := enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T
    let GO := enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T
    let outer := finiteUnionExitSet J.toFiniteUnion s T
    (∑ n ∈ Finset.range N, ((EA ∘ₘ gamma n).restrict outer)) univ ≤ 1 ∧
      (∑ n ∈ Finset.range N, GA ∘ₘ gamma n) ≤
        (GO P).restrict {p | p.velocity 0 ∈ c.active} := by
  classical
  let gamma := enlargedVisitEntrance hlam hLam A c J s T P
  let GA := enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) T
  let GW := enlargedVisitGreenKernel hlam hLam A (visitWaitingUnion c J) T
  let EA := enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T
  let EW := enlargedVisitExitKernel hlam hLam A (visitWaitingUnion c J) T
  let EO := enlargedVisitExitKernel hlam hLam A J.toFiniteUnion T
  let beta := enlargedVisitOutgoing hlam hLam A c J s T P
  let outer := finiteUnionExitSet J.toFiniteUnion s T
  have hT := hP.1.trans_lt hP.2.1
  have hGle : (∑ n ∈ Finset.range N, GA ∘ₘ gamma n) ≤
    (enlargedVisitGreenKernel hlam hLam A J.toFiniteUnion T) P := by
    rw [enlargedAlternating_green hlam hLam A c J s T hT P hP N]
    calc
      _ ≤ ∑ n ∈ Finset.range N, (GA ∘ₘ gamma n + GW ∘ₘ beta n) :=
        Finset.sum_le_sum (fun _ _ => le_add_of_nonneg_right (Measure.zero_le _))
      _ ≤ _ := (le_add_of_nonneg_left (Measure.zero_le _)).trans
        (le_add_of_nonneg_right (Measure.zero_le _))
  have hEle : (∑ n ∈ Finset.range N, (EA ∘ₘ gamma n).restrict outer) ≤ EO P := by
    have enlargedAlternating_exit :
      let EA := enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T
      let EW := enlargedVisitExitKernel hlam hLam A (visitWaitingUnion c J) T
      let EO := enlargedVisitExitKernel hlam hLam A J.toFiniteUnion T
      let gamma := enlargedVisitEntrance hlam hLam A c J s T P
      let beta := enlargedVisitOutgoing hlam hLam A c J s T P
      let outer := finiteUnionExitSet J.toFiniteUnion s T
      EO P = visitInitialExit P (visitEntranceInterval c) outer EW +
        ∑ n ∈ Finset.range N,
          ((EA ∘ₘ gamma n).restrict outer + (EW ∘ₘ beta n).restrict outer) +
            EO ∘ₘ gamma N := by
      apply alternating_exit_of_nested_splitting
      · exact (enlargedInitial_nested hlam hLam A c J s T hT P hP).2
      · intro n
        exact (enlargedEntrance_nested hlam hLam A c J s T hT P hP n).2
      · intro n
        exact (enlargedOutgoing_nested hlam hLam A c J s T hT P n).2
    rw [enlargedAlternating_exit]
    calc
      _ ≤ ∑ n ∈ Finset.range N,
          ((EA ∘ₘ gamma n).restrict outer + (EW ∘ₘ beta n).restrict outer) :=
        Finset.sum_le_sum (fun _ _ => le_add_of_nonneg_right (Measure.zero_le _))
      _ ≤ _ := (le_add_of_nonneg_left (Measure.zero_le _)).trans
        (le_add_of_nonneg_right (Measure.zero_le _))
  refine ⟨(hEle univ).trans_eq (by
    change (if h : P ∈ enlargedVisitPoleSet J.toFiniteUnion T then
      finiteUnionExit hlam hLam A J.toFiniteUnion T
        (enlargedVisitPole _ T ⟨P, h⟩) else 0) univ = 1
    rw [dite_eq_left ⟨hP.2.1, by simpa [Interval.toFiniteUnion_carrier] using hP.2.2⟩, measure_univ]), ?_⟩
  have hrestrict := Measure.restrict_mono (subset_refl {p : Point | p.velocity 0 ∈ c.active})
    hGle
  rw [(Measure.restrict_eq_self_of_ae_mem (by
    apply ae_finsetSum_measure_iff.mpr
    intro n _
    classical
    apply Measure.ae_comp_of_ae_ae
      (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)
    apply Filter.Eventually.of_forall
    intro p
    change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
      finiteUnionGreen hlam hLam A (visitActiveUnion c J) T
        (enlargedVisitPole _ T ⟨p, hp⟩) else 0), q.velocity 0 ∈ c.active
    split
    · rename_i hp
      exact (visitUnionGreen_ae_velocity hlam hLam A (visitActiveUnion c J) T
        (enlargedVisitPole _ T ⟨p, hp⟩)).mono fun q hq =>
          ((visitActiveUnion_carrier c J).le hq).1
    · simp))] at hrestrict
  exact hrestrict

open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Zero-extension domination of every supplied velocity-strip kernel -/

/-- Every stationary velocity interval is contained in the full velocity domain. -/
theorem strip_subset_fullspace H t :
    movingDomain (intervalDomain H) (fun _ => 0) t ⊆
      movingDomain autonomousWholeDomain (fun _ => 0) t := by
  change _ ⊆ movingDomain (wholeSpace 1) (fun _ => 0) t
  rw [movingDomain_wholeSpace]
  exact subset_univ _

open scoped ENNReal

/-! # Full-space occupation action in the enlarged recursion's physical coordinates -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (P : Point)

/-- The full-space occupation has the literal iterated physical kernel action. -/
theorem enlargedFullSpaceOccupation_lintegral T
    F (hF : Measurable F) :
    (∫⁻ p, F p ∂enlargedFullSpaceOccupation hlam hLam A P T) =
      ∫⁻ t in Ioc 0 T, ∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
        ∂kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal t)
          (P.position 0, P.velocity 0) := by
  have hm : Measurable (fun tz : ℝ × Z => enlargedTerminalPoint (P.time + tz.1) tz.2) := by
    unfold enlargedTerminalPoint
    exact (KineticPoint.measurable_equivProd_symm 1).comp
      ((measurable_const.add measurable_fst).prodMk
        ((measurable_pi_iff.mpr (fun _ => measurable_fst.comp measurable_snd)).prodMk
          (measurable_pi_iff.mpr (fun _ => measurable_snd.comp measurable_snd))))
  unfold enlargedFullSpaceOccupation
  rw [lintegral_map hF hm]
  exact Measure.lintegral_compProd (hF.comp hm)

/-- Full-space occupation can equally be integrated over the literal elapsed-time subtype. -/
theorem enlargedFullSpaceOccupation_elapsed_lintegral T (hT : 0 < T)
    F (hF : Measurable F) :
    (∫⁻ p, F p ∂enlargedFullSpaceOccupation hlam hLam A P T) =
      ∫⁻ t : ElapsedTime (ENNReal.ofReal T),
        ∫⁻ z, F (enlargedTerminalPoint (P.time + t.1) z)
          ∂kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal t.1)
            (P.position 0, P.velocity 0) ∂elapsedVolume (ENNReal.ofReal T) := by
  let E := fullSpaceEvolution hlam hLam A
  let f := fun t => ∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
    ∂kernelXV E (Real.toNNReal t) (P.position 0, P.velocity 0)
  have hm : Measurable (fun tz : ℝ × Z => F (enlargedTerminalPoint (P.time + tz.1) tz.2)) := by
    apply hF.comp
    unfold enlargedTerminalPoint
    exact (KineticPoint.measurable_equivProd_symm 1).comp
      ((measurable_const.add measurable_fst).prodMk
        ((measurable_pi_iff.mpr (fun _ => measurable_fst.comp measurable_snd)).prodMk
          (measurable_pi_iff.mpr (fun _ => measurable_snd.comp measurable_snd))))
  have hf : Measurable f := hm.lintegral_kernel_prod_right'
    (κ := physicalElapsedKernel E (P.position 0, P.velocity 0))
  have he : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ENNReal.ofReal T} = Ioo 0 T := by
    ext t
    simp [mem_ofPred_eq, mem_Ioo, ENNReal.ofReal_lt_ofReal_iff hT]
  have hmap : (elapsedVolume (ENNReal.ofReal T)).map Subtype.val = volume.restrict (Ioo 0 T) :=
    (map_comap_subtype_coe (measurableSet_elapsedTime (ENNReal.ofReal T)) volume).trans
      (congrArg (fun B => volume.restrict B) he)
  rw [enlargedFullSpaceOccupation_lintegral hlam hLam A P T F hF]
  change (∫⁻ t in Ioc 0 T, f t) = ∫⁻ t, f t.1 ∂elapsedVolume (ENNReal.ofReal T)
  rw [← lintegral_map hf measurable_subtype_coe, hmap]
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]

/-- Time autonomy identifies an absolute native query with the scalar elapsed kernel. -/
theorem enlargedFullSpace_native_elapsed_lintegral t (ht : 0 ≤ t)
    F (hF : Measurable F) :
    (∫⁻ w, F ⟨P.time + t, w.2, w.1⟩
      ∂(fullSpaceEvolution hlam hLam A).2.master
        (wholeSpaceQuery P.time (P.time + t) (by linarith) P.velocity P.position)) =
      ∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
        ∂kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal t)
          (P.position 0, P.velocity 0) := by
  let E := fullSpaceEvolution hlam hLam A
  let q := wholeSpaceQuery P.time (P.time + t) (by linarith) P.velocity P.position
  have hq : autonomousQueryShift (-P.time) q =
      wholeQuery (Real.toNNReal t) (P.position 0, P.velocity 0) := by
    apply Subtype.ext
    dsimp [autonomousQueryShift, q, wholeQuery, wholeSpaceQuery]
    rw [max_eq_left ht]
    have hx := by
      funext i
      exact congrArg P.position (Subsingleton.elim 0 i)
    have hv := by
      funext i
      exact congrArg P.velocity (Subsingleton.elim 0 i)
    rw [hx, hv]
    congr 1 <;> ring
  have hk := fullspace_kernel_timeShift A E
    (fullSpaceEvolution_spec hlam hLam A) (-P.time) q
  rw [hq] at hk
  change (∫⁻ w, F ⟨P.time + t, w.2, w.1⟩ ∂E.2.master q) =
    ∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
      ∂(E.2.master (wholeQuery (Real.toNNReal t) (P.position 0, P.velocity 0))).map nativeToXV
  have hm := lintegral_map
    (hF.comp (measurable_enlargedTerminalPoint (P.time + t))) nativeToXV_measurable
      (μ := E.2.master (wholeQuery (Real.toNNReal t) (P.position 0, P.velocity 0)))
  change _ = ∫⁻ z, (F ∘ enlargedTerminalPoint (P.time + t)) z ∂_
  rw [hm, hk]
  apply lintegral_congr
  intro w
  congr 1
  apply KineticPoint.ext
  · rfl
  · funext i
    exact congrArg w.2 (Subsingleton.elim i 0)
  · funext i
    exact congrArg w.1 (Subsingleton.elim i 0)

end

/-! # Domination of finite enlarged active occupations by full-space evolution -/

/-- Every killed strip occupation is dominated by the full-space physical occupation. -/
theorem enlarged_stripGreen_le_fullspace
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H P (T : ℝ) (hT : 0 < T)
    (hv : P.velocity 0 ∈ H.carrier) :
    stripGreen hlam hLam A H (P.time + T)
      ⟨P, WithTop.coe_lt_coe.mpr (by linarith), hv⟩ ≤
      enlargedFullSpaceOccupation hlam hLam A P T := by
  let e : StripPole H (P.time + T) :=
    ⟨P, WithTop.coe_lt_coe.mpr (by linarith), hv⟩
  let E := fullSpaceEvolution hlam hLam A
  have hmono :=
    domainMonotone_of_realizes (evolutionCoefficient A.a) (identityDrift 1) E.2
      (by
        obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, hmono, -⟩ :=
          exists_terminalEvolution_of_classical 1 (by omega) lam Lam 1 1
            hlam hLam one_pos le_rfl autonomousWholeDomain (fun _ => 0)
            (evolutionCoefficient A.a) (identityDrift 1) autonomousWholeDomain_admissible
            (zeroCurve_piecewiseC1 1) (evolutionCoefficient_smooth A)
            (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
            (identityDrift_smooth 1) (identityDrift_bounds 1).1 (identityDrift_bounds 1).2
        simpa [fullSpaceEvolution_unique A E (S, K) (fullSpaceEvolution_spec hlam hLam A) ⟨hc, hi, he, hcomp⟩] using hmono)
      (intervalDomain H) (fun _ => 0) (intervalDomain_admissible H)
      (zeroCurve_piecewiseC1 1) (strip_subset_fullspace H) (stripEvolution hlam hLam A H).1 (stripEvolution hlam hLam A H).2 (stripEvolution_spec hlam hLam A H)
  apply Measure.le_iff.mpr
  intro B hB
  let F : Point → ℝ≥0∞ := B.indicator 1
  have hF : Measurable F := measurable_one.indicator hB
  rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB]
  change (∫⁻ p, F p ∂stripGreen hlam hLam A H (P.time + T) e) ≤
    _
  have stripGreen_lintegral :
    (∫⁻ p, F p ∂stripGreen hlam hLam A H (P.time + T) e) =
    ∫⁻ τ, ∫⁻ w, F (elapsedPhysicalPoint e.1.time (τ, w))
      ∂(stripEvolution hlam hLam A H).2.master
        (elapsedQuery e.1.time (stripPoleState H (P.time + T) e) τ)
      ∂elapsedVolume (stripHorizon (P.time + T) e.1.time) := stripGreenOfKernel_spec H _ (P.time + T) e F hF
  rw [stripGreen_lintegral,
    enlargedFullSpaceOccupation_elapsed_lintegral hlam hLam A P T hT F hF]
  have hh : stripHorizon ((P.time + T : ℝ) : WithTop ℝ) P.time = ENNReal.ofReal T := by
    simp [stripHorizon]
  change (∫⁻ t, ∫⁻ w, F (elapsedPhysicalPoint P.time (t, w))
    ∂(stripEvolution hlam hLam A H).2.master (elapsedQuery P.time (stripPoleState H (P.time + T) e) t)
    ∂elapsedVolume (stripHorizon ((P.time + T : ℝ) : WithTop ℝ) P.time)) ≤
      _
  rw [hh]
  apply lintegral_mono
  intro t
  have hi := lintegral_mono' (hmono (elapsedQuery P.time (stripPoleState H (P.time + T) e) t)) (f := fun w => F ⟨P.time + t.1, w.2, w.1⟩) le_rfl
  exact hi.trans_eq (enlargedFullSpace_native_elapsed_lintegral
    hlam hLam A P t.1 t.2.1.le F hF)

/-- Every finite enlarged active sum is dominated by the actual full-space occupation. -/
theorem enlarged_active_occupation_le_fullspace
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J T (hT : 0 < T)
    P (hv : P.velocity 0 ∈ J.carrier) N :
    (∑ n ∈ Finset.range N,
      enlargedActivePiece hlam hLam A c J P.time (P.time + T) P n) ≤
        enlargedFullSpaceOccupation hlam hLam A P T := by
  classical
  have h := (enlarged_piece_domination hlam hLam A c J P.time (P.time + T) P ⟨le_rfl, by linarith, hv⟩ N).2
  apply (h.trans Measure.restrict_le_self).trans
  have hp : P ∈ enlargedVisitPoleSet J.toFiniteUnion (P.time + T) :=
    ⟨by linarith, by simpa [Interval.toFiniteUnion_carrier] using hv⟩
  change (if h : P ∈ enlargedVisitPoleSet J.toFiniteUnion (P.time + T) then
    finiteUnionGreen hlam hLam A J.toFiniteUnion (P.time + T)
      (enlargedVisitPole _ _ ⟨P, h⟩) else 0) ≤ _
  rw [dite_eq_left hp]
  exact enlarged_stripGreen_le_fullspace hlam hLam A _ P T hT
    (finiteUnionComponentPole J.toFiniteUnion (P.time + T)
      (enlargedVisitPole _ _ ⟨P, hp⟩)).2.2

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
