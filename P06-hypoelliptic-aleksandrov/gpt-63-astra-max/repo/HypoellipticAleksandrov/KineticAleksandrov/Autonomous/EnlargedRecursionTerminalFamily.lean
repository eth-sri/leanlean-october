module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.IntegratedVelocity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassCylinderCount

/-! # Active pieces in the canonical enlarged-strip decomposition

Source: companion paper, Lemma 8.6. These are actual kernel mixtures,
not arbitrary families with a proposed domination property.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory ProbabilityTheory HypoellipticAleksandrov
open scoped Classical

section
variable {lam Lam : ℝ}

/-- The physical Green kernel before a finite horizon, including initial poles. -/
def enlargedVisitGreenKernel (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) :
    Kernel Point Point :=
  visitExtendKernel (enlargedVisitPoleSet H T) (measurableSet_enlargedVisitPoleSet H T)
    (fun p => finiteUnionGreen hlam hLam A H T (enlargedVisitPole H T p))
    ((finiteUnionGreen_measurable hlam hLam A H T).comp
      (measurable_enlargedVisitPole H T))

/-- The occupation measure of active piece number `n+1`. -/
def enlargedActivePiece (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) : Measure Point :=
  enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ
    enlargedVisitEntrance hlam hLam A c J s T P n

/-- The actual terminal family at time `b`, with the zero-duration initial value included. -/
def enlargedActiveTerminalFamily (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ)
    (p : Point) : Measure Point :=
  if p.time = b ∧ p.velocity 0 ∈ (visitActiveUnion c J).carrier then Measure.dirac p
  else (enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) b p).restrict
    {z | z.time = b}

/-- The first `N` active terminal measures, using actual mixtures against visit starts. -/
def enlargedActiveTerminal (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (N : ℕ) (b : ℝ) : Measure Point :=
  ∑ n ∈ Finset.range N,
    (enlargedVisitEntrance hlam hLam A c J s T P n).bind
      (enlargedActiveTerminalFamily hlam hLam A c J b)

end

/-- Insert the observation time into physical position-velocity coordinates. -/
def enlargedTerminalPoint (b : ℝ) (z : Z) : Point :=
  ⟨b, fun _ => z.1, fun _ => z.2⟩

section
variable {lam Lam : ℝ}

/-- The source full-space terminal measure in the same physical spacetime coordinates. -/
def enlargedFullSpaceTerminal (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (P : Point) (b : ℝ) : Measure Point :=
  (kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal (b - P.time))
    (P.position 0, P.velocity 0)).map (enlargedTerminalPoint b)

/-- Full-space occupation on the elapsed source window, retaining physical spacetime. -/
def enlargedFullSpaceOccupation (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (P : Point) (T : ℝ) : Measure Point :=
  ((volume.restrict (Ioc 0 T)) ⊗ₘ
    physicalElapsedKernel (fullSpaceEvolution hlam hLam A)
      (P.position 0, P.velocity 0)).map
        (fun tz => enlargedTerminalPoint (P.time + tz.1) tz.2)

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory ProbabilityTheory HypoellipticAleksandrov

/-! # Full-space bounds used in the enlarged-strip quadratic count -/

/-- Inserting time in scalar physical coordinates is measurable. -/
theorem measurable_enlargedTerminalPoint b :
    Measurable (enlargedTerminalPoint b) := (KineticPoint.measurable_equivProd_symm 1).comp
    (measurable_const.prodMk
      ((Measurable.of_eval fun _ => measurable_fst).prodMk
        (Measurable.of_eval fun _ => measurable_snd)))

/-- The physical spacetime map for elapsed occupation is measurable. -/
theorem measurable_enlargedOccupationPoint (P : Point) :
    Measurable (fun tz : ℝ × Z => enlargedTerminalPoint (P.time + tz.1) tz.2) :=
      (KineticPoint.measurable_equivProd_symm 1).comp
        ((measurable_const.add measurable_fst).prodMk
          ((Measurable.of_eval fun _ => measurable_fst.comp measurable_snd).prodMk
            (Measurable.of_eval fun _ => measurable_snd.comp measurable_snd)))

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- Full-space terminal measures have mass at most one. -/
theorem enlargedFullSpaceTerminal_mass_le_one P b :
    enlargedFullSpaceTerminal hlam hLam A P b univ ≤ 1 := by
  change ((kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal (b - P.time))
    (P.position 0, P.velocity 0)).map (enlargedTerminalPoint b)) univ ≤ 1
  rw [Measure.map_apply (measurable_enlargedTerminalPoint b)
    MeasurableSet.univ, preimage_univ]
  exact kernelXV_mass_le_one _ _ _

/-- Full-space occupation of a physical velocity band is its elapsed probability integral. -/
theorem enlargedFullSpaceOccupation_band_eq P T r :
    enlargedFullSpaceOccupation hlam hLam A P T {p | |p.velocity 0| ≤ 3 * r} =
      ∫⁻ t in Ioc 0 T, kernelXV (fullSpaceEvolution hlam hLam A)
        (Real.toNNReal t) (P.position 0, P.velocity 0) {w | |w.2| ≤ 3 * r} := by
  have hB : MeasurableSet {p : Point | |p.velocity 0| ≤ 3 * r} :=
    measurableSet_le (continuous_abs.measurable.comp
      ((continuous_apply 0).comp continuous_velocity).measurable) measurable_const
  change ((volume.restrict (Ioc 0 T) ⊗ₘ
    physicalElapsedKernel (fullSpaceEvolution hlam hLam A)
      (P.position 0, P.velocity 0)).map
        (fun tz => enlargedTerminalPoint (P.time + tz.1) tz.2)) _ = _
  rw [Measure.map_apply (measurable_enlargedOccupationPoint P) hB,
    Measure.compProd_apply (hB.preimage (measurable_enlargedOccupationPoint P))]
  rfl

end

/-! # Support of the canonical enlarged-strip visit count

The initial atom is retained at the starting time; every subsequent entrance
is restricted to the literal internal face in the open observation slab.
-/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (hs : s ≤ P.time) (hT : P.time < T)
include hs hT

/-- Every canonical entrance lies between the initial time and the horizon. -/
theorem enlargedVisitEntrance_ae_support n :
    ∀ᵐ p ∂enlargedVisitEntrance hlam hLam A c J s T P n,
      s ≤ p.time ∧ p.time < T ∧ p.velocity 0 ∈ closure c.entrance := by
  cases n with
  | zero =>
    unfold enlargedVisitEntrance visitGamma visitInitial
    split
    · rename_i hv
      apply (ae_dirac_iff ?_).mpr
      · exact ⟨hs, hT, hv⟩
      · exact (isClosed_le continuous_const continuous_time).measurableSet.inter
          ((isOpen_lt continuous_time continuous_const).measurableSet.inter
            (isClosed_closure.measurableSet.preimage
              ((continuous_apply 0).comp continuous_velocity).measurable))
    · exact (ae_restrict_mem
        (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
          (fun _ hp => ⟨hp.1.le, hp.2.1, frontier_subset_closure hp.2.2.1⟩)
  | succ n =>
    exact (ae_restrict_mem
      (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
        (fun _ hp => ⟨hp.1.le, hp.2.1, frontier_subset_closure hp.2.2.1⟩)

/-- The canonical counting measure has the same time and entrance support as its pieces. -/
theorem enlargedVisitStarts_ae_support :
    ∀ᵐ p ∂enlargedVisitStarts hlam hLam A c J s T P,
      s ≤ p.time ∧ p.time < T ∧ p.velocity 0 ∈ closure c.entrance :=
  Measure.ae_sum_iff.mpr (enlargedVisitEntrance_ae_support hlam hLam A c J s T P hs hT)

end

/-! # Finite quadratic Green integrals for enlarged-strip entrances -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- On poles after `s`, the enlarged Green kernel agrees with a finite clipped kernel. -/
theorem enlargedVisitGreen_comp_eq_clipped H s T
    (mu : Measure Point) (hs : ∀ᵐ p ∂mu, s ≤ p.time) :
    enlargedVisitGreenKernel hlam hLam A H T ∘ₘ mu =
      visitUnionGreenKernel hlam hLam A H (s - 1) T ∘ₘ mu := by
  classical
  apply Measure.comp_congr
  filter_upwards [hs] with p hp
  change (if h : p ∈ enlargedVisitPoleSet H T then
    finiteUnionGreen hlam hLam A H T (enlargedVisitPole H T ⟨p, h⟩) else 0) =
      (if h : p ∈ visitPoleSet H (s - 1) T then
        finiteUnionGreen hlam hLam A H T
          (visitPoleInclusion H (s - 1) T ⟨p, h⟩) else 0)
  have he : p ∈ enlargedVisitPoleSet H T ↔ p ∈ visitPoleSet H (s - 1) T := by
    constructor
    · intro h
      exact ⟨by linarith, h⟩
    · exact fun h => h.2
  by_cases h : p ∈ enlargedVisitPoleSet H T
  · rw [dite_eq_left h, dite_eq_left (he.mp h)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (fun hh => h (he.mpr hh))]

/-- Each actual active occupation is finite, although its unrestricted kernel is not uniform. -/
theorem enlargedActivePiece_isFiniteMeasure c J s T
    P (hs : s ≤ P.time) (hT : P.time < T) n :
    IsFiniteMeasure (enlargedActivePiece hlam hLam A c J s T P n) := by
  unfold enlargedActivePiece
  rw [enlargedVisitGreen_comp_eq_clipped hlam hLam A (visitActiveUnion c J) s T _
    ((enlargedVisitEntrance_ae_support hlam hLam A c J s T P hs hT n).mono
      fun _ hp => hp.1)]
  infer_instance

/-- Actual enlarged exit mixtures remain in the closed active interval. -/
theorem enlargedActiveExitMixture_ae_velocity c J T
    (mu : Measure Point) :
    ∀ᵐ q ∂(enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ mu),
      q.velocity 0 ∈ closure c.active := by
  classical
  apply Measure.ae_comp_of_ae_ae
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Filter.Eventually.of_forall
  intro p
  change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
    finiteUnionExit hlam hLam A (visitActiveUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩) else 0), q.velocity 0 ∈ closure c.active
  split
  · rename_i hp
    apply (visitUnionExit_ae_velocity hlam hLam A (visitActiveUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩)).mono
    intro q hq
    apply closure_mono _ hq
    rw [visitActiveUnion_carrier]
    exact inter_subset_left
  · simp

/-- The quadratic is integrable against each finite enlarged active exit mixture. -/
theorem enlargedQuadratic_integrable_exit c J T
    (mu : Measure Point) [IsFiniteMeasure mu] :
    Integrable (fun q => visitQuadratic c (q.velocity 0))
      (enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ mu) := by
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    ((visitQuadratic_smooth c).continuous.comp
      ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable
  filter_upwards [enlargedActiveExitMixture_ae_velocity hlam hLam A c J T mu]
    with q hq
  change ‖visitQuadratic c (q.velocity 0)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (visitQuadratic_nonneg c hq)]
  exact visitQuadratic_le c _

/-- Every actual entrance satisfies the integrated quadratic identity on its active domain. -/
theorem enlargedQuadratic_entrance_green_identity c J s T P
    (hs : s ≤ P.time) (hT : P.time < T)
    (hJ : closure c.active ⊆ J.carrier) n :
    (∫ p, visitQuadratic c (p.velocity 0)
      ∂enlargedVisitEntrance hlam hLam A c J s T P n) =
      (∫ p, visitQuadratic c (p.velocity 0)
        ∂(enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ
          enlargedVisitEntrance hlam hLam A c J s T P n)) +
      ∫ p, 2 * A.a (p.position 0) (p.velocity 0)
        ∂(enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ
          enlargedVisitEntrance hlam hLam A c J s T P n) := by
  classical
  let mu := enlargedVisitEntrance hlam hLam A c J s T P n
  let E := enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T
  let G := enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) T
  let f := fun p : Point => visitQuadratic c (p.velocity 0)
  let g := fun p : Point => 2 * A.a (p.position 0) (p.velocity 0)
  have hE :=
    enlargedQuadratic_integrable_exit hlam hLam A c J T mu
  have : IsFiniteMeasure (G ∘ₘ mu) :=
    enlargedActivePiece_isFiniteMeasure hlam hLam A c J s T P hs hT n
  have hG : Integrable g (G ∘ₘ mu) := visitCoefficient_integrable hlam A _
  have hiE : Integrable (∫ q, f q ∂E ·) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hE
    exact hE.integral_comp
  have hiG : Integrable (∫ q, g q ∂G ·) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hG
    exact hG.integral_comp
  have hp : f =ᵐ[mu] fun p => (∫ q, f q ∂E p) + ∫ q, g q ∂G p := by
    filter_upwards [show ∀ᵐ p ∂enlargedVisitEntrance hlam hLam A c J s T P n, p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T from by
        apply (enlargedVisitEntrance_ae_support hlam hLam A c J s T P hs hT n).mono
        intro p hp
        refine ⟨hp.2.1, ?_⟩
        rw [visitActiveUnion_carrier]
        have hv := visitClosedEntrance_subset_active c hp.2.2
        exact ⟨hv, hJ (subset_closure hv)⟩]
      with p hp
    let ep := enlargedVisitPole (visitActiveUnion c J) T ⟨p, hp⟩
    have he : E p = finiteUnionExit hlam hLam A (visitActiveUnion c J) T ep := by
      change (if ht : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
        finiteUnionExit hlam hLam A (visitActiveUnion c J) T
          (enlargedVisitPole _ T ⟨p, ht⟩) else 0) = _
      rw [dite_eq_left]
    have hg : G p = finiteUnionGreen hlam hLam A (visitActiveUnion c J) T ep := by
      change (if ht : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
        finiteUnionGreen hlam hLam A (visitActiveUnion c J) T
          (enlargedVisitPole _ T ⟨p, ht⟩) else 0) = _
      rw [dite_eq_left]
    have hh := visitQuadratic_active_identity hlam hLam A c J T ep
    have hn : (fun q : Point => -2 * A.a (q.position 0) (q.velocity 0)) = -g := by
      funext q
      dsimp [g]
      ring
    rw [← he, ← hg, hn] at hh
    change f p = (∫ q, f q ∂E p) - ∫ q, -g q ∂G p at hh
    rw [integral_neg, sub_neg_eq_add] at hh
    exact hh
  rw [integral_congr_ae hp, integral_add hiE hiG]
  rw [nested_integral_bind mu E E.measurable f hE,
    nested_integral_bind mu G G.measurable g hG]

end

/-! # The quadratic exit term retains only the actual terminal slice -/

/-- An outer interval containing the closed active interval does not clip its component. -/
theorem enlarged_activeUnion_eq c J
    (hJ : closure c.active ⊆ J.carrier) :
    visitActiveUnion c J = c.activeInterval.toFiniteUnion := by
  have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by
    linarith [c.positive]
  have hl : J.lo < c.vbar - 3 * c.r / 4 := by
    apply (hJ ?_).1
    rw [Clock.active, closure_Ioo ho.ne]
    exact ⟨le_rfl, ho.le⟩
  have hu : c.vbar + 3 * c.r / 4 < J.hi := by
    apply (hJ ?_).2
    rw [Clock.active, closure_Ioo ho.ne]
    exact ⟨ho.le, le_rfl⟩
  unfold visitActiveUnion
  rw [max_eq_left hl.le, min_eq_left hu.le]
  unfold visitIntervalUnion
  rw [dite_eq_left ho]
  rfl

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- Away from terminal time, actual active exits carry zero quadratic value. -/
theorem enlargedActiveExit_ae_quadratic_zero_or_terminal c J T
    (hJ : closure c.active ⊆ J.carrier) (mu : Measure Point) :
    ∀ᵐ q ∂(enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ mu),
      q.time = T ∨ visitQuadratic c (q.velocity 0) = 0 := by
  classical
  have hm : MeasurableSet {q : Point | q.time = T ∨
      visitQuadratic c (q.velocity 0) = 0} :=
    (isClosed_eq continuous_time continuous_const).measurableSet.union
      (isClosed_eq ((visitQuadratic_smooth c).continuous.comp
        ((continuous_apply 0).comp continuous_velocity)) continuous_const).measurableSet
  apply Measure.ae_comp_of_ae_ae hm
  apply Filter.Eventually.of_forall
  intro p
  rw [enlarged_activeUnion_eq c J hJ]
  change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet c.activeInterval.toFiniteUnion T then
    finiteUnionExit hlam hLam A c.activeInterval.toFiniteUnion T
      (enlargedVisitPole _ T ⟨p, hp⟩) else 0), _
  split
  · rename_i hp
    have hb : ∀ᵐ q ∂finiteUnionExit hlam hLam A c.activeInterval.toFiniteUnion T
        (enlargedVisitPole _ T ⟨p, hp⟩), q ∈ stripClosedExit c.activeInterval T :=
          stripExitOfRealization_compl_closedExit hlam hLam A c.activeInterval
            (stripEvolution hlam hLam A c.activeInterval)
            (stripEvolution_spec hlam hLam A c.activeInterval) T
            (finiteUnionComponentPole _ T (enlargedVisitPole _ T ⟨p, hp⟩))
    apply hb.mono
    intro q hq
    rcases hq with hq | hq
    · exact Or.inl hq.1
    · right
      rcases hq.2 with hv | hv
      · exact hv ▸ (visitQuadratic_endpoints c).1
      · exact hv ▸ (visitQuadratic_endpoints c).2
  · simp

/-- At the horizon, the actual terminal mixture is precisely the restricted exit mixture. -/
theorem enlargedActiveTerminal_bind_eq_restrict c J T
    (mu : Measure Point) (ht : ∀ᵐ p ∂mu, p.time < T) :
    mu.bind (enlargedActiveTerminalFamily hlam hLam A c J T) =
      (enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ mu).restrict
        {q | q.time = T} := by
  classical
  let E := enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T
  let S : Set Point := {q | q.time = T}
  have hS : MeasurableSet S := (isClosed_eq continuous_time continuous_const).measurableSet
  have he : enlargedActiveTerminalFamily hlam hLam A c J T =ᵐ[mu]
      fun p => (E p).restrict S := by
    filter_upwards [ht] with p hp
    unfold enlargedActiveTerminalFamily
    grind
  rw [Measure.bind_congr_right he]
  ext B hB
  rw [Measure.bind_apply hB (Measure.measurable_of_measurable_coe _ fun B hB => by
    simp_rw [Measure.restrict_apply hB]
    exact E.measurable_coe (hB.inter hS)).aemeasurable, Measure.restrict_apply hB,
    Measure.bind_apply (hB.inter hS) E.aemeasurable]
  apply lintegral_congr
  intro p
  exact Measure.restrict_apply hB

end

/-! # Summing the enlarged-strip quadratic identities -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (hs : s ≤ P.time) (hT : P.time < T)
include hs hT

/-- Terminal mixtures at the observation horizon are finite for each finite entrance. -/
theorem enlarged_terminalPiece_isFiniteMeasure n :
    IsFiniteMeasure ((enlargedVisitEntrance hlam hLam A c J s T P n).bind
      (enlargedActiveTerminalFamily hlam hLam A c J T)) := by
  rw [enlargedActiveTerminal_bind_eq_restrict hlam hLam A c J T _
    ((enlargedVisitEntrance_ae_support hlam hLam A c J s T P hs hT n).mono
      fun _ hp => hp.2.1)]
  infer_instance

section
variable (hJ : closure c.active ⊆ J.carrier)
include hJ

/-- The terminal contribution has the quadratic maximum times its actual terminal mass. -/
theorem enlargedQuadratic_exit_integral_le_terminal_mass n :
    (∫ q, visitQuadratic c (q.velocity 0)
      ∂(enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ
        enlargedVisitEntrance hlam hLam A c J s T P n)) ≤
    9 * c.r ^ 2 / 16 *
      (((enlargedVisitEntrance hlam hLam A c J s T P n).bind
        (enlargedActiveTerminalFamily hlam hLam A c J T)) univ).toReal := by
  let mu := enlargedVisitEntrance hlam hLam A c J s T P n
  have ht := (enlargedVisitEntrance_ae_support hlam hLam A c J s T P hs hT n).mono
    fun _ hp => hp.2.1
  have : IsFiniteMeasure (mu.bind
      (enlargedActiveTerminalFamily hlam hLam A c J T)) :=
    enlarged_terminalPiece_isFiniteMeasure hlam hLam A c J s T P hs hT n
  have hi := (enlargedQuadratic_integrable_exit hlam hLam A c J T mu).restrict
    (s := {q | q.time = T})
  rw [← enlargedActiveTerminal_bind_eq_restrict hlam hLam A c J T mu ht] at hi
  rw [(show (∫ q, visitQuadratic c (q.velocity 0) ∂(enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ mu)) = ∫ q, visitQuadratic c (q.velocity 0) ∂mu.bind (enlargedActiveTerminalFamily hlam hLam A c J T) from by
      rw [enlargedActiveTerminal_bind_eq_restrict hlam hLam A c J T mu ht]
      symm
      rw [← integral_indicator (isClosed_eq continuous_time continuous_const).measurableSet]
      apply integral_congr_ae
      filter_upwards [enlargedActiveExit_ae_quadratic_zero_or_terminal
        hlam hLam A c J T hJ mu] with q hq
      rcases hq with hq | hq
      · simp [hq]
      · simp_all)]
  simpa [integral_const, smul_eq_mul, Measure.real, mul_comm] using
    integral_mono_ae hi (integrable_const (9 * c.r ^ 2 / 16))
      (Filter.Eventually.of_forall fun q => visitQuadratic_le c (q.velocity 0))

/-- The exact quadratic count inequality for the canonical finite active pieces. -/
theorem enlargedQuadratic_partial_mass_bound N :
    5 * c.r ^ 2 / 16 *
      (∑ n ∈ Finset.range N,
        (enlargedVisitEntrance hlam hLam A c J s T P n univ).toReal) ≤
    9 * c.r ^ 2 / 16 *
      (∑ n ∈ Finset.range N,
        (((enlargedVisitEntrance hlam hLam A c J s T P n).bind
          (enlargedActiveTerminalFamily hlam hLam A c J T)) univ).toReal) +
    2 * Lam *
      (∑ n ∈ Finset.range N,
        (enlargedActivePiece hlam hLam A c J s T P n univ).toReal) := by
  have h := Finset.sum_le_sum (s := Finset.range N) (fun n _ => by
    have : IsFiniteMeasure (enlargedActivePiece hlam hLam A c J s T P n) :=
      enlargedActivePiece_isFiniteMeasure hlam hLam A c J s T P hs hT n
    exact (show 5 * c.r ^ 2 / 16 * (enlargedVisitEntrance hlam hLam A c J s T P n univ).toReal ≤ ∫ p, visitQuadratic c (p.velocity 0) ∂enlargedVisitEntrance hlam hLam A c J s T P n from by
        have hm := enlargedVisitEntrance_ae_support hlam hLam A c J s T P hs hT n
        have h := integral_mono_ae (integrable_const (5 * c.r ^ 2 / 16)) (by
          apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
            ((visitQuadratic_smooth c).continuous.comp
              ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable
          filter_upwards [hm] with p hp
          change ‖visitQuadratic c (p.velocity 0)‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg
            ((by positivity : 0 ≤ 5 * c.r ^ 2 / 16).trans
              (visitQuadratic_entrance_lower c hp.2.2))]
          exact visitQuadratic_le c _)
          (hm.mono fun _ hp => visitQuadratic_entrance_lower c hp.2.2)
        simpa [integral_const, smul_eq_mul, Measure.real, mul_comm] using h).trans
        ((enlargedQuadratic_entrance_green_identity
          hlam hLam A c J s T P hs hT hJ n).le.trans
            (add_le_add (enlargedQuadratic_exit_integral_le_terminal_mass
              hlam hLam A c J s T P hs hT hJ n)
                (visitCoefficient_integral_le hlam A
                  (enlargedActivePiece hlam hLam A c J s T P n)))))
  simpa [Finset.mul_sum, Finset.sum_add_distrib] using h

end

end

/-! # Outer-independent bounds for canonical enlarged visit counts

Only the exact finite-piece occupation and terminal domination conclusions
are hypotheses here, as they belong to the enlarged recursion.
-/

/-- Source horizon conversion for the quadratic count inequality. -/
theorem enlarged_mass_arithmetic {r R M D : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hD : 0 ≤ D) (hM : 5 * r ^ 2 / 16 * M ≤ 9 * r ^ 2 / 16 + D * R * r) :
    M ≤ (9 / 5 + 16 / 5 * D) * (1 + R / r) := by
  have hraw : M ≤ 9 / 5 + 16 / 5 * D * (R / r) := by
    have hd : M ≤ (9 * r ^ 2 / 16 + D * R * r) / (5 * r ^ 2 / 16) :=
      (le_div_iff₀ (by positivity : 0 < 5 * r ^ 2 / 16)).mpr
        (by simpa [mul_comm] using hM)
    convert hd using 1
    field_simp
  have hx := div_nonneg hR hr.le
  nlinarith

open Filter
open SectionTwo TheoremA Evolution
open scoped Topology

/-! # Right horizon limits of the actual finite-strip exit measures -/

/-- The actual occupation measure has no mass on a fixed physical time slice. -/
theorem enlarged_stripGreen_time_slice_zero
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H e b :
    stripGreen hlam hLam A H ⊤ e {p | p.time = b} = 0 := by
  have h := stripGreen_timeMarginal hlam hLam A H ⊤ e {b}
    (measurableSet_singleton b)
  simp_all

/-- Every compact smooth probe has the correct right limit as its exit horizon decreases. -/
theorem enlarged_exit_probe_right_limit
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H e
    (b : ℝ) (hb : e.1.time < b) f :
    let t := fun n : ℕ => b + 1 / (n + 1)
    let ht := fun n => hb.trans (show b < t n by
      dsimp [t]
      exact lt_add_of_pos_right b (by positivity))
    Tendsto (fun n => ∫ p, exitProbePhysical f p
      ∂stripExit hlam hLam A H (t n) (stripPoleFinite H e (t n) (ht n)))
      atTop (𝓝 (∫ p, exitProbePhysical f p
        ∂stripExit hlam hLam A H b (stripPoleFinite H e b hb))) := by
  let t := fun n : ℕ => b + 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : e.1.time < t n := hb.trans (lt_add_of_pos_right b (by positivity))
  let G := stripGreen hlam hLam A H ⊤ e
  let g := forwardScalarOperator A.a (exitProbePhysical f)
  let D := fun n : ℕ => {p : Point | p.time < t n}
  have hanti : Antitone D := by
    intro n m hnm p hp
    have hn : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
    have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    change p.time < _ at hp
    change p.time < _
    linarith
  have hD : (⋂ n, D n) = {p : Point | p.time ≤ b} := by
    ext p
    constructor
    · intro hp
      exact ge_of_tendsto (by
        simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add b)
        (Filter.Eventually.of_forall fun n => (show p.time < t n from mem_iInter.mp hp n).le)
    · intro hp
      apply mem_iInter.mpr
      intro n
      exact hp.trans_lt (lt_add_of_pos_right b (by positivity))
  have hi := tendsto_setIntegral_of_antitone
    (fun n => (isOpen_lt continuous_time continuous_const).measurableSet) hanti
      (⟨0, (show Integrable (exitProbeOperatorDatum A f) (stripGreen hlam hLam A H (⊤) e) from by
          let g := exitProbeOperatorDatum A f
          obtain ⟨C, -, hg⟩ := g.exists_bound
          exact integrable_bounded_real _ g g.measurable C hg).integrableOn⟩ : ∃ n, IntegrableOn g (D n) G)
  rw [hD] at hi
  have hae : {p : Point | p.time ≤ b} =ᵐ[G] {p | p.time < b} := by
    have hn : ∀ᵐ p ∂G, p.time ≠ b := by
      rw [ae_iff]
      simpa using enlarged_stripGreen_time_slice_zero hlam hLam A H e b
    filter_upwards [hn] with p hp
    grind
  rw [Measure.restrict_congr_set hae] at hi
  have hp B hB := by
    have h := stripExitOfRealization_probe_integral hlam hLam A H
      (stripEvolution hlam hLam A H)
      (stripEvolution_spec hlam hLam A H) B (stripPoleFinite H e B hB) f
    change _ = exitProbePhysical f e.1 + ∫ p, g p
      ∂stripGreen hlam hLam A H B (stripPoleFinite H e B hB) at h
    rw [stripGreen_finite_restrict_infinite] at h
    exact h
  have hf := hi.const_add (exitProbePhysical f e.1)
  rw [← hp b hb] at hf
  exact hf.congr (fun n => (hp (t n) (ht n)).symm)

/-! # Closed early-time exit domination at an intermediate observation time -/

/-- Nonnegative compact smooth physical probes determine order of finite measures. -/
theorem enlarged_physical_measure_le {mu nu : Measure Point}
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (h : ∀ f, (∀ p, 0 ≤ exitProbePhysical f p) →
      (∫ p, exitProbePhysical f p ∂mu) ≤ ∫ p, exitProbePhysical f p ∂nu) : mu ≤ nu := by
  let e := reconstructionPhysicalHomeomorph
  have hm : mu.map e.symm ≤ nu.map e.symm := by
    apply measure_le_of_smooth_integral_le isOpen_univ (by simp)
    intro f hf hc _ hn
    let F : exitProbeSubmodule := ⟨f, hf, hc⟩
    have hi rho : (∫ x, f x ∂rho.map e.symm) =
        ∫ p, exitProbePhysical F p ∂rho :=
      integral_map e.symm.measurable.aemeasurable hf.continuous.measurable.aestronglyMeasurable
    rw [hi, hi]
    exact h F (fun p => hn _)
  have hb (rho : Measure Point) : (rho.map e.symm).map e = rho := by
    rw [Measure.map_map e.measurable e.symm.measurable]
    simp
  have hmap := Measure.map_mono hm e.measurable
  rwa [hb, hb] at hmap

/-! # Physical-to-subtype mixtures for the canonical enlarged-strip kernels -/

/-- Mapping the union poles back recovers the entire supported physical source. -/
theorem enlargedUnionPoleMeasure_map H T mu
    (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T) :
    (visitUnionPoleMeasure H T mu).map Subtype.val = mu := by
  apply visitPoleMeasure_map_comap _ (measurableSet_finiteUnionPole H T)
  exact hmu.mono fun p hp => ⟨WithTop.coe_lt_coe.mpr hp.1, hp.2⟩

/-- Any actual union-pole family has the same mixture as its physical zero extension. -/
theorem enlargedExtendKernel_comp_unionPole H T
    f (hf : Measurable f)
    mu (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T) :
    visitExtendKernel (enlargedVisitPoleSet H T) (measurableSet_enlargedVisitPoleSet H T)
      (fun p => f (enlargedVisitPole H T p)) (hf.comp (measurable_enlargedVisitPole H T))
      ∘ₘ mu = (visitUnionPoleMeasure H T mu).bind f := by
  classical
  let nu := visitUnionPoleMeasure H T mu
  let k := visitExtendKernel (enlargedVisitPoleSet H T) (measurableSet_enlargedVisitPoleSet H T)
    (fun p => f (enlargedVisitPole H T p)) (hf.comp (measurable_enlargedVisitPole H T))
  change mu.bind k = nu.bind f
  rw [← enlargedUnionPoleMeasure_map H T mu hmu]
  apply (nested_bind_map nu Subtype.val measurable_subtype_coe k k.measurable).trans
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
theorem enlargedGreenKernel_comp_poles
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H T mu
    (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T) :
    enlargedVisitGreenKernel hlam hLam A H T ∘ₘ mu =
      finiteUnionGreenMixture hlam hLam A H T (visitUnionPoleMeasure H T mu) :=
  enlargedExtendKernel_comp_unionPole H T _ (finiteUnionGreen_measurable hlam hLam A H T)
    mu hmu

/-- The actual physical exit composition is exactly the nested theorem's exit mixture. -/
theorem enlargedExitKernel_comp_poles
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H T mu
    (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T) :
    enlargedVisitExitKernel hlam hLam A H T ∘ₘ mu =
      finiteUnionExitMixture hlam hLam A H T (visitUnionPoleMeasure H T mu) :=
  enlargedExtendKernel_comp_unionPole H T _ (finiteUnionExit_measurable hlam hLam A H T)
    mu hmu

/-! # Strict future support of the actual enlarged exit kernels -/

/-- Every actual enlarged exit occurs strictly after its pole time. -/
theorem enlargedVisitExitKernel_ae_time_gt
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H T p :
    ∀ᵐ q ∂enlargedVisitExitKernel hlam hLam A H T p, p.time < q.time := by
  classical
  change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet H T then
    finiteUnionExit hlam hLam A H T (enlargedVisitPole H T ⟨p, hp⟩) else 0), _
  split
  · rename_i hp
    have h : ∀ᵐ q ∂finiteUnionExit hlam hLam A H T
        (enlargedVisitPole H T ⟨p, hp⟩), q ∈ finiteUnionExitSet H p.time T :=
          finiteUnionExit_compl_exit hlam hLam A H p.time T
            (enlargedVisitPole H T ⟨p, hp⟩) le_rfl
    apply h.mono
    intro q hq
    rcases hq with hq | hq
    · exact hq.1 ▸ hp.1
    · exact hq.1
  · simp

/-! # A stopped terminal cap and earlier restart exits do not overlap -/

/-- Terminal occupation at `b` and any earlier exit subset together are bounded by the
actual stopped exit at `b`. The later recursion horizon `T` remains unchanged. -/
theorem enlarged_stripExit_cap_and_early_le
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H e
    (b T : ℝ) hb (hBT : b ≤ T)
    B (hB : MeasurableSet B) (hsub : B ⊆ {p | p.time < b}) :
    (stripExit hlam hLam A H b (stripPoleFinite H e b hb)).restrict
      {p | p.time = b} +
    (stripExit hlam hLam A H T
      (stripPoleFinite H e T (hb.trans_le hBT))).restrict B ≤
        stripExit hlam hLam A H b (stripPoleFinite H e b hb) := by
  let E := stripExit hlam hLam A H b (stripPoleFinite H e b hb)
  have hpre : MeasurableSet {p : Point | p.time < b} :=
    (isOpen_lt continuous_time continuous_const).measurableSet
  have heB := congrArg (·.restrict B)
    (stripExit_horizon_consistency hlam hLam A H e
      T b (hb.trans_le hBT) hb b hBT le_rfl)
  simp only [Measure.restrict_restrict hB, inter_eq_left.mpr hsub] at heB
  rw [heB]
  have hd : Disjoint {p : Point | p.time = b} {p | p.time < b} := by
    grind
  calc
    _ ≤ E.restrict {p | p.time = b} + E.restrict {p | p.time < b} :=
      add_le_add le_rfl (Measure.restrict_mono_set E hsub)
    _ = E.restrict ({p | p.time = b} ∪ {p | p.time < b}) :=
      (Measure.restrict_union hd hpre).symm
    _ ≤ E := Measure.restrict_le_self

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory
open scoped Classical

/-! # The actual terminal family and its disjoint earlier exits -/

/-- Every actual terminal family has mass at most one, including zero-duration poles. -/
theorem enlarged_terminal_family_mass_le_one
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J b p :
    enlargedActiveTerminalFamily hlam hLam A c J b p univ ≤ 1 := by
  unfold enlargedActiveTerminalFamily
  split
  · simp
  · apply (Measure.restrict_le_self univ).trans
    change (if hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then
      finiteUnionExit hlam hLam A (visitActiveUnion c J) b
        (enlargedVisitPole _ _ ⟨p, hp⟩) else 0) univ ≤ 1
    split
    · simp
    · exact zero_le

/-- Every actual terminal fiber is finite. -/
instance enlarged_terminal_family_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) (p : Point) :
    IsFiniteMeasure (enlargedActiveTerminalFamily hlam hLam A c J b p) :=
  ⟨(enlarged_terminal_family_mass_le_one hlam hLam A c J b p).trans_lt
    ENNReal.one_lt_top⟩

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
