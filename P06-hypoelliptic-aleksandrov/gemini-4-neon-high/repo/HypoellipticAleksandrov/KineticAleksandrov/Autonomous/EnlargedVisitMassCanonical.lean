module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ActiveTerminalDominationPoint
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionInitial
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionLower
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitTimeCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassSummation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Filter Real Finset
open MeasureTheory Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval)

section
open ProbabilityTheory
/-- Integrating two actual kernel actions preserves their pointwise sum inequality. -/
theorem enlarged_integral_kernel_pair_le
    (K L : Kernel Point Point) (mu : Measure Point) [IsFiniteMeasure mu]
    (f g : Point → ℝ) (hK : Integrable f (K ∘ₘ mu)) (hL : Integrable f (L ∘ₘ mu))
    (hg : Integrable g mu)
    (hstep : ∀ᵐ p ∂mu, (∫ q, f q ∂K p) + (∫ q, f q ∂L p) ≤ g p) :
    (∫ q, f q ∂K ∘ₘ mu) + (∫ q, f q ∂L ∘ₘ mu) ≤ ∫ p, g p ∂mu := by
  have hiK : Integrable (fun p => ∫ q, f q ∂K p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hK
    simpa only [Kernel.const_apply] using hK.integral_comp
  have hiL : Integrable (fun p => ∫ q, f q ∂L p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hL
    simpa only [Kernel.const_apply] using hL.integral_comp
  rw [nested_integral_bind mu K K.measurable f hK,
    nested_integral_bind mu L L.measurable f hL, ← integral_add hiK hiL]
  exact integral_mono_ae (hiK.add hiL) hg hstep

/-- Integrating one actual kernel action preserves a pointwise bound. -/
theorem enlarged_integral_kernel_le
    (K : Kernel Point Point) (mu : Measure Point) [IsFiniteMeasure mu]
    (f g : Point → ℝ) (hK : Integrable f (K ∘ₘ mu)) (hg : Integrable g mu)
    (hstep : ∀ᵐ p ∂mu, (∫ q, f q ∂K p) ≤ g p) :
    (∫ q, f q ∂K ∘ₘ mu) ≤ ∫ p, g p ∂mu := by
  have hiK : Integrable (fun p => ∫ q, f q ∂K p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hK
    simpa only [Kernel.const_apply] using hK.integral_comp
  rw [nested_integral_bind mu K K.measurable f hK]
  exact integral_mono_ae hiK hg hstep

/-- Finite nonnegative terminal spends telescope through successive active and waiting values. -/
theorem enlarged_terminal_values_telescope (U R D : ℕ → ℝ)
    (hU : ∀ n, 0 ≤ U n) (ha : ∀ n, D n + R n ≤ U n)
    (hw : ∀ n, U (n + 1) ≤ R n) (N : ℕ) :
    (∑ n ∈ range N, D n) ≤ U 0 := by
  have hh : ∀ N, (∑ n ∈ range N, D n) + U N ≤ U 0 := by
    intro N
    induction N with
    | zero => simp only [range_zero, sum_empty, zero_add, le_refl]
    | succ N ih =>
      rw [sum_range_succ]
      linarith [ha N, hw N]
  linarith [hh N, hU N]
end

section
open HypoellipticAleksandrov ProbabilityTheory Parabolic SectionTwo TheoremA Evolution
open scoped Classical
/-- A supplied homogeneous potential bounds the actual finite enlarged terminal sum. -/
theorem enlarged_terminal_stopped_potential_le (s T b : ℝ)
    (P : Point) (hs : s ≤ P.time) (hT : P.time < T) (hBT : b ≤ T)
    (hJ : closure c.active ⊆ J.carrier) (u : Point → ℝ)
    (hphi : IsKineticC112On u {p | p.time < b})
    (hc : ContinuousOn u {p | p.time ≤ b}) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ p, p.time ≤ b → |u p| ≤ M)
    (hop : ∀ p, p.time < b → forwardScalarOperator A.a u p = 0)
    (hn : ∀ p, p.time ≤ b → 0 ≤ u p) (N : ℕ) :
    (∫ q, enlargedStoppedPotential b u q
      ∂enlargedActiveTerminal hH hLE hlam hLam A c J s T P N b) ≤
        enlargedStoppedPotential b u P := by
  let V := enlargedStoppedPotential b u
  let D : Set Point := {q | q.time < b}
  have hD : MeasurableSet D := (isOpen_lt continuous_time continuous_const).measurableSet
  let Sin := visitBoundary s T (visitEntranceInterval c) J
  let Sout := visitBoundary s T (visitActiveInterval c) J
  have hi : MeasurableSet Sin := measurableSet_visitBoundary s T _ J
  have ho : MeasurableSet Sout := measurableSet_visitBoundary s T _ J
  let EA := enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T
  let EW := enlargedVisitExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) T
  let KA := EA.restrict (ho.inter hD)
  let KW := EW.restrict hi
  let KT := enlargedTerminalFamilyKernel hH hLE hlam hLam A c J b
  let gamma := enlargedVisitEntrance hH hLE hlam hLam A c J s T P
  let beta := enlargedVisitOutgoing hH hLE hlam hLam A c J s T P
  let U := fun n => ∫ p, V p ∂gamma n
  let R := fun n => ∫ p, V p ∂(beta n).restrict D
  let W := fun n => ∫ p, V p ∂KT ∘ₘ gamma n
  have hint (mu : Measure Point) [IsFiniteMeasure mu] : Integrable V mu :=
    enlargedStoppedPotential_integrable b u hc M hM hbound mu
  have hnV (p : Point) : 0 ≤ V p := by
    dsimp [V, enlargedStoppedPotential]
    split
    · exact hn p ‹p.time ≤ b›
    · exact le_rfl
  have hka (n : ℕ) : KA ∘ₘ gamma n = (beta n).restrict D := by
    change (gamma n).bind (fun p => (EA p).restrict (Sout ∩ D)) = _
    rw [← nested_bind_restrict (gamma n) EA EA.measurable _ (ho.inter hD)]
    change (EA ∘ₘ gamma n).restrict (Sout ∩ D) =
      ((EA ∘ₘ gamma n).restrict Sout).restrict D
    rw [Measure.restrict_restrict hD, inter_comm]
  have hkw (n : ℕ) : KW ∘ₘ beta n = gamma (n + 1) := by
    change (beta n).bind (fun p => (EW p).restrict Sin) = _
    rw [← nested_bind_restrict (beta n) EW EW.measurable Sin hi]
    rfl
  have ha (n : ℕ) : W n + R n ≤ U n := by
    have hp :=
      (enlargedVisitEntrance_ae_support hH hLE hlam hLam A c J s T P hs hT n).mono
        fun _ hp => enlarged_closedEntrance_subset_active c hp.2.2
    have hh := enlarged_integral_kernel_pair_le KT KA (gamma n) V V
      (hint _) (hint _) (hint _) (hp.mono fun p hp =>
        enlarged_active_stopped_step hH hLE hlam hLam A c J b T hBT hJ u hphi hc M hM
          hbound hop hn p hp (Sout ∩ D) (ho.inter hD) inter_subset_right)
    rw [hka n] at hh
    exact hh
  have hw (n : ℕ) : U (n + 1) ≤ R n := by
    have hh := enlarged_integral_kernel_le KW (beta n) V (D.indicator V)
      (hint _) ((hint _).indicator hD) (Eventually.of_forall fun p =>
        enlarged_waiting_stopped_step hH hLE hlam hLam A (visitWaitingUnion c J) b T hBT
          u hphi hc M hM hbound hop hn p Sin hi)
    rw [hkw n, integral_indicator hD] at hh
    exact hh
  have hinit : U 0 ≤ V P := by
    change (∫ p, V p ∂visitInitial P (visitEntranceInterval c) Sin EW) ≤ V P
    unfold visitInitial
    split
    · rw [integral_dirac]
    · have hh := enlarged_waiting_stopped_step hH hLE hlam hLam A (visitWaitingUnion c J)
        b T hBT u hphi hc M hM hbound hop hn P Sin hi
      apply hh.trans
      by_cases hp : P ∈ D
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp]
        exact hnV P
  have hsum := (enlarged_terminal_values_telescope U R W
    (fun n => integral_nonneg hnV) ha hw N).trans hinit
  change (∫ p, V p ∂∑ n ∈ range N, KT ∘ₘ gamma n) ≤ V P
  rw [integral_finsetSum_measure (fun n _ => hint (KT ∘ₘ gamma n))]
  exact hsum
end

section
open HypoellipticAleksandrov ProbabilityTheory
open scoped Classical
/-- Each actual terminal fiber is carried by the observation-time slice. -/
theorem enlarged_terminal_family_ae_time (b : ℝ) (p : Point) :
    ∀ᵐ q ∂enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p, q.time = b := by
  unfold enlargedActiveTerminalFamily
  split
  · rename_i hp
    exact (ae_dirac_iff (isClosed_eq continuous_time continuous_const).measurableSet).mpr hp.1
  · exact ae_restrict_mem (isClosed_eq continuous_time continuous_const).measurableSet

/-- Every finite sum of actual enlarged terminal pieces is finite. -/
instance enlargedActiveTerminal_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (N : ℕ) (b : ℝ) :
    IsFiniteMeasure (enlargedActiveTerminal hH hLE hlam hLam A c J s T P N b) := by
  change IsFiniteMeasure (∑ n ∈ range N,
    enlargedTerminalFamilyKernel hH hLE hlam hLam A c J b ∘ₘ
      enlargedVisitEntrance hH hLE hlam hLam A c J s T P n)
  infer_instance

/-- The actual finite terminal sum retains its literal observation time. -/
theorem enlargedActiveTerminal_ae_time (s T : ℝ)
    (P : Point) (N : ℕ) (b : ℝ) :
    ∀ᵐ q ∂enlargedActiveTerminal hH hLE hlam hLam A c J s T P N b, q.time = b := by
  apply ae_finsetSum_measure_iff.mpr
  intro n _
  change ∀ᵐ q ∂(enlargedTerminalFamilyKernel hH hLE hlam hLam A c J b ∘ₘ
    enlargedVisitEntrance hH hLE hlam hLam A c J s T P n), q.time = b
  apply Measure.ae_comp_of_ae_ae (isClosed_eq continuous_time continuous_const).measurableSet
  exact Eventually.of_forall fun p =>
    enlarged_terminal_family_ae_time hH hLE hlam hLam A c J b p
end

section
open HypoellipticAleksandrov ProbabilityTheory Parabolic SectionTwo TheoremA Evolution
/-- At every observation time in the source window, the genuine finite terminal sum is
bounded by the FULL-SPACE terminal measure. Initial-time entrance atoms are retained. -/
theorem enlarged_active_terminal_le_fullspace (s T : ℝ)
    (P : Point) (hs : s ≤ P.time) (hT : P.time < T)
    (hJ : closure c.active ⊆ J.carrier) (N : ℕ) (b : ℝ)
    (hb : P.time ≤ b) (hBT : b ≤ T) :
    enlargedActiveTerminal hH hLE hlam hLam A c J s T P N b ≤
      enlargedFullSpaceTerminal hH hLE hlam hLam A P b := by
  let mu := enlargedActiveTerminal hH hLE hlam hLam A c J s T P N b
  let nu := enlargedFullSpaceTerminal hH hLE hlam hLam A P b
  have : IsFiniteMeasure nu := ⟨(enlargedFullSpaceTerminal_mass_le_one
    hH hLE hlam hLam A P b).trans_lt ENNReal.one_lt_top⟩
  apply enlarged_physical_measure_le
  intro f hf0
  let G : EvolutionAmbientState 1 → ℝ :=
    fun z => f.1 ((evolutionProdCLE 1).symm (b, z.1, z.2))
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := f.2.1.comp
    ((evolutionProdCLE 1).symm.contDiff.comp
      (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)))
  obtain ⟨C, hC⟩ := f.2.2.exists_bound_of_continuous f.2.1.continuous
  let F : BoundedBorel (EvolutionAmbientState 1) :=
    ⟨G, hG.continuous.measurable, max C 0, le_max_right _ _, fun z => by
      have hx : |G z| ≤ C := by
        simpa only [norm_eq_abs] using (hC ((evolutionProdCLE 1).symm (b, z.1, z.2)))
      exact hx.trans (le_max_left _ _)⟩
  have hF0 : ∀ z, 0 ≤ F z := fun z => hf0 ⟨b, z.2, z.1⟩
  obtain ⟨u, hphi, hc, ⟨M, hM, hbound⟩, hop, hn, ht, hr⟩ :=
    enlarged_exists_fullspace_potential hH hLE hlam hLam A b F hG hF0
  have hp : enlargedStoppedPotential b u =ᵐ[mu] exitProbePhysical f := by
    filter_upwards [enlargedActiveTerminal_ae_time hH hLE hlam hLam A c J s T P N b]
      with p hp
    rw [show enlargedStoppedPotential b u p = u p from ite_eq_left hp.le, ht p hp]
    change f.1 ((evolutionProdCLE 1).symm (b, p.velocity, p.position)) =
      f.1 ((evolutionProdCLE 1).symm (p.time, p.velocity, p.position))
    rw [hp]
  have hh := enlarged_terminal_stopped_potential_le hH hLE hlam hLam A c J s T b P hs hT
    hBT hJ u hphi hc M hM hbound hop hn N
  change (∫ p, enlargedStoppedPotential b u p ∂mu) ≤ enlargedStoppedPotential b u P at hh
  rw [integral_congr_ae hp, show enlargedStoppedPotential b u P = u P from ite_eq_left hb,
    hr P hb] at hh
  have he : (∫ z, F z ∂(fullSpaceEvolution hH hLE hlam hLam A).2.master
      (wholeSpaceQuery P.time b hb P.velocity P.position)) =
      ∫ p, exitProbePhysical f p ∂nu := by
    have hi := enlargedFullSpace_native_terminal_integral hH hLE hlam hLam A P b hb
      (exitProbePhysical f) (exitProbePhysical_continuous_compact f).1.measurable
    change (∫ z, F z ∂(fullSpaceEvolution hH hLE hlam hLam A).2.master
      (wholeSpaceQuery P.time b hb P.velocity P.position)) = _ at hi
    unfold nu enlargedFullSpaceTerminal
    rw [integral_map (enlargedTerminalPoint_measurable b).aemeasurable
      (exitProbePhysical_continuous_compact f).1.measurable.aestronglyMeasurable]
    exact hi
  rw [he] at hh
  exact hh
end

section
open HypoellipticAleksandrov ProbabilityTheory
/-- The sum of active terminal masses at the recursion horizon is at most one. -/
theorem enlarged_active_terminal_mass_le_one (s T : ℝ)
    (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier)
    (hJ : closure c.active ⊆ J.carrier) (N : ℕ) :
    enlargedActiveTerminal hH hLE hlam hLam A c J s T P N T univ ≤ 1 := by
  let gamma := enlargedVisitEntrance hH hLE hlam hLam A c J s T P
  let E := enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T
  let outer := finiteUnionExitSet J.toFiniteUnion s T
  have hpiece (n : ℕ) :
      (gamma n).bind (enlargedActiveTerminalFamily hH hLE hlam hLam A c J T) ≤
        (E ∘ₘ gamma n).restrict outer := by
    rw [enlargedActiveTerminal_bind_eq_restrict hH hLE hlam hLam A c J T (gamma n)
      ((enlargedVisitEntrance_ae_support hH hLE hlam hLam A c J s T P hP.1 hP.2.1 n).mono
        fun _ hp => hp.2.1)]
    apply Measure.restrict_mono_ae
    filter_upwards [enlargedActiveExitMixture_ae_velocity hH hLE hlam hLam A c J T (gamma n)]
      with q hq
    intro ht
    apply Or.inl
    refine ⟨ht, ?_⟩
    rw [Interval.toFiniteUnion_carrier]
    exact subset_closure (hJ hq)
  have hsum := sum_le_sum (s := range N) (fun n _ => hpiece n)
  exact (hsum univ).trans
    (enlarged_piece_domination hH hLE hlam hLam A c J s T P hP N).1
end

section
open ProbabilityTheory HypoellipticAleksandrov
section
variable (s T : ℝ) (P : Point) (hs : s ≤ P.time) (hT : P.time < T)
include hs hT

/-- Entrance support gives an integrable quadratic with its exact source lower bound. -/
theorem enlargedQuadratic_entrance_lower_integral (n : ℕ) :
    5 * c.r ^ 2 / 16 *
      (enlargedVisitEntrance hH hLE hlam hLam A c J s T P n univ).toReal ≤
      ∫ p, visitQuadratic c (p.velocity 0)
        ∂enlargedVisitEntrance hH hLE hlam hLam A c J s T P n := by
  have hm := enlargedVisitEntrance_ae_support hH hLE hlam hLam A c J s T P hs hT n
  have hi : Integrable (fun p => visitQuadratic c (p.velocity 0))
      (enlargedVisitEntrance hH hLE hlam hLam A c J s T P n) := by
    apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
      (((visitQuadratic_smooth c).continuous.comp
        ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable)
    filter_upwards [hm] with p hp
    change ‖visitQuadratic c (p.velocity 0)‖ ≤ 9 * c.r ^ 2 / 16
    rw [norm_eq_abs, abs_of_nonneg
      ((by positivity : 0 ≤ 5 * c.r ^ 2 / 16).trans
        (visitQuadratic_entrance_lower c hp.2.2))]
    exact visitQuadratic_le c _
  have h := integral_mono_ae (integrable_const (5 * c.r ^ 2 / 16)) hi
    (hm.mono fun _ hp => visitQuadratic_entrance_lower c hp.2.2)
  simpa only [integral_const, smul_eq_mul, Measure.real, mul_comm] using h

/-- Terminal mixtures at the observation horizon are finite for each finite entrance. -/
theorem enlarged_terminalPiece_isFiniteMeasure (n : ℕ) :
    IsFiniteMeasure ((enlargedVisitEntrance hH hLE hlam hLam A c J s T P n).bind
      (enlargedActiveTerminalFamily hH hLE hlam hLam A c J T)) := by
  rw [enlargedActiveTerminal_bind_eq_restrict hH hLE hlam hLam A c J T _
    ((enlargedVisitEntrance_ae_support hH hLE hlam hLam A c J s T P hs hT n).mono
      fun _ hp => hp.2.1)]
  infer_instance

/-- The terminal contribution has the quadratic maximum times its actual terminal mass. -/
theorem enlargedQuadratic_exit_integral_le_terminal_mass
    (hJ : closure c.active ⊆ J.carrier) (n : ℕ) :
    (∫ q, visitQuadratic c (q.velocity 0)
      ∂(enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ
        enlargedVisitEntrance hH hLE hlam hLam A c J s T P n)) ≤
    9 * c.r ^ 2 / 16 *
      (((enlargedVisitEntrance hH hLE hlam hLam A c J s T P n).bind
        (enlargedActiveTerminalFamily hH hLE hlam hLam A c J T)) univ).toReal := by
  let mu := enlargedVisitEntrance hH hLE hlam hLam A c J s T P n
  have ht := (enlargedVisitEntrance_ae_support hH hLE hlam hLam A c J s T P hs hT n).mono
    fun _ hp => hp.2.1
  have : IsFiniteMeasure (mu.bind
      (enlargedActiveTerminalFamily hH hLE hlam hLam A c J T)) :=
    enlarged_terminalPiece_isFiniteMeasure hH hLE hlam hLam A c J s T P hs hT n
  have hi := (enlargedQuadratic_integrable_exit hH hLE hlam hLam A c J T mu).restrict
    (s := {q | q.time = T})
  rw [← enlargedActiveTerminal_bind_eq_restrict hH hLE hlam hLam A c J T mu ht] at hi
  rw [enlargedQuadratic_exit_integral_eq_terminal hH hLE hlam hLam A c J T hJ mu ht]
  have h := integral_mono_ae hi (integrable_const (9 * c.r ^ 2 / 16))
    (Eventually.of_forall fun q => visitQuadratic_le c (q.velocity 0))
  simpa only [integral_const, smul_eq_mul, Measure.real, mul_comm] using h

/-- The exact quadratic count inequality for the canonical finite active pieces. -/
theorem enlargedQuadratic_partial_mass_bound
    (hJ : closure c.active ⊆ J.carrier) (N : ℕ) :
    5 * c.r ^ 2 / 16 *
      (∑ n ∈ range N,
        (enlargedVisitEntrance hH hLE hlam hLam A c J s T P n univ).toReal) ≤
    9 * c.r ^ 2 / 16 *
      (∑ n ∈ range N,
        (((enlargedVisitEntrance hH hLE hlam hLam A c J s T P n).bind
          (enlargedActiveTerminalFamily hH hLE hlam hLam A c J T)) univ).toReal) +
    2 * Lam *
      (∑ n ∈ range N,
        (enlargedActivePiece hH hLE hlam hLam A c J s T P n univ).toReal) := by
  have h := sum_le_sum (s := range N) (fun n _ => by
    have : IsFiniteMeasure (enlargedActivePiece hH hLE hlam hLam A c J s T P n) :=
      enlargedActivePiece_isFiniteMeasure hH hLE hlam hLam A c J s T P hs hT n
    exact (enlargedQuadratic_entrance_lower_integral
      hH hLE hlam hLam A c J s T P hs hT n).trans
        ((enlargedQuadratic_entrance_green_identity
          hH hLE hlam hLam A c J s T P hs hT hJ n).le.trans
            (add_le_add (enlargedQuadratic_exit_integral_le_terminal_mass
              hH hLE hlam hLam A c J s T P hs hT hJ n)
                (visitCoefficient_integral_le hlam A
                  (enlargedActivePiece hH hLE hlam hLam A c J s T P n)))))
  simpa only [mul_sum, sum_add_distrib] using h

/-- Actual active pieces have the physical active-velocity support. -/
theorem enlargedActivePiece_ae_active (n : ℕ) :
    ∀ᵐ q ∂enlargedActivePiece hH hLE hlam hLam A c J s T P n,
      q.velocity 0 ∈ c.active := by
  unfold enlargedActivePiece
  rw [enlargedVisitGreen_comp_eq_clipped hH hLE hlam hLam A (visitActiveUnion c J) s T _
    ((enlargedVisitEntrance_ae_support hH hLE hlam hLam A c J s T P hs hT n).mono
      fun _ hp => hp.1)]
  exact visitActiveGreenMixture_ae_active hH hLE hlam hLam A c J (s - 1) T _

end

/-- Finite active occupation sums inherit the full-space velocity-band capacity. -/
theorem enlargedActivePiece_partial_capacity_of_domination (T : ℝ)
    (P : Point) (hT : 0 < T) (hbar : |c.vbar| = 2 * c.r) (N : ℕ)
    (hOccupation : (∑ n ∈ range N,
      enlargedActivePiece hH hLE hlam hLam A c J P.time (P.time + T) P n) ≤
        enlargedFullSpaceOccupation hH hLE hlam hLam A P T) :
    (∑ n ∈ range N,
      (enlargedActivePiece hH hLE hlam hLam A c J P.time (P.time + T) P n univ).toReal) ≤
        (64 * c.r / lam) * sqrt (2 * Lam * T) := by
  let gm := enlargedActivePiece hH hLE hlam hLam A c J P.time (P.time + T) P
  have hPT : P.time < P.time + T := by linarith
  have : ∀ n, IsFiniteMeasure (gm n) := fun n =>
    enlargedActivePiece_isFiniteMeasure hH hLE hlam hLam A c J P.time (P.time + T)
      P le_rfl hPT n
  let B : Set Point := {q | |q.velocity 0| ≤ 3 * c.r}
  have hB : MeasurableSet B := measurableSet_le
    (continuous_abs.measurable.comp ((continuous_apply 0).comp continuous_velocity).measurable)
    measurable_const
  have hs : ∀ᵐ q ∂(∑ n ∈ range N, gm n), q ∈ B := by
    apply ae_finsetSum_measure_iff.mpr
    intro n _
    apply (enlargedActivePiece_ae_active hH hLE hlam hLam A c J P.time (P.time + T)
      P le_rfl hPT n).mono
    intro q hq
    have hv := (c.active_abs_bounds hq).2
    rw [hbar] at hv
    change |q.velocity 0| ≤ 3 * c.r
    linarith
  have he := congrArg (fun m : Measure Point => m univ)
    (Measure.restrict_eq_self_of_ae_mem hs)
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at he
  have hb := (hOccupation B).trans
    (enlargedFullSpaceOccupation_band_le hH hLE hlam hLam A P T c.r hT c.positive)
  rw [he] at hb
  have hradius := c.positive
  have hnon : 0 ≤ (64 * c.r / lam) * sqrt (2 * Lam * T) := by positivity
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal hnon, visit_partial_real_mass gm N univ MeasurableSet.univ] at hr
  exact hr

/-- Source horizon conversion for the quadratic count inequality. -/
theorem enlarged_mass_arithmetic {r R M D : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hD : 0 ≤ D) (hM : 5 * r ^ 2 / 16 * M ≤ 9 * r ^ 2 / 16 + D * R * r) :
    M ≤ (9 / 5 + 16 / 5 * D) * (1 + R / r) := by
  have hraw : M ≤ 9 / 5 + 16 / 5 * D * (R / r) := by
    have hd : M ≤ (9 * r ^ 2 / 16 + D * R * r) / (5 * r ^ 2 / 16) :=
      (le_div_iff₀ (by positivity : 0 < 5 * r ^ 2 / 16)).mpr
        (by simpa only [mul_comm] using hM)
    convert hd using 1
    field_simp
  have hx := div_nonneg hR hr.le
  nlinarith
end

section
open HypoellipticAleksandrov
/-- An explicit ellipticity-only constant for the enlarged-strip visit count. -/
def enlargedVisitMassConstant (lam Lam : ℝ) : ℝ :=
  9 / 5 + 16 / 5 * (128 * Lam / lam * sqrt (2 * Lam))

/-- The explicit counting constant is positive under the source ellipticity assumptions. -/
theorem enlargedVisitMassConstant_pos {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) : 0 < enlargedVisitMassConstant lam Lam := by
  have hLp := hlam.trans_le hLam
  unfold enlargedVisitMassConstant
  positivity

section
variable (R T : ℝ) (P : Point) (hR : 0 < R) (hT : 0 < T) (hTR : T ≤ R ^ 2) (hbar : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier) (hvel : P.velocity 0 ∈ closure c.entrance)
include hR hT hTR hbar hJ hvel

/-- The actual enlarged count has the source horizon bound independently of the outer interval. -/
theorem enlargedVisitStarts_mass_le :
    enlargedVisitStarts hH hLE hlam hLam A c J P.time (P.time + T) P univ ≤
      ENNReal.ofReal (enlargedVisitMassConstant lam Lam * (1 + R / c.r)) := by
  have hPT : P.time < P.time + T := by linarith
  have hv :=
    hJ (subset_closure (enlarged_closedEntrance_subset_active c hvel))
  have hLn := hlam.le.trans hLam
  have hr := c.positive
  have hsqrt : sqrt T ≤ R := by
    have h := sqrt_le_sqrt hTR
    rw [sqrt_sq_eq_abs, abs_of_pos hR] at h
    exact h
  have hscale : (64 * c.r / lam) * sqrt (2 * Lam * T) ≤
      (64 * c.r / lam) * (sqrt (2 * Lam) * R) := by
    rw [sqrt_mul (by positivity : 0 ≤ 2 * Lam)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsqrt (sqrt_nonneg _)) (by positivity)
  apply visit_sum_mass_le_of_partial_mass_le
  intro N
  let mu := enlargedVisitEntrance hH hLE hlam hLam A c J P.time (P.time + T) P
  have hm := enlargedQuadratic_partial_mass_bound hH hLE hlam hLam A c J
    P.time (P.time + T) P le_rfl hPT hJ N
  let tm := fun n => (mu n).bind
    (enlargedActiveTerminalFamily hH hLE hlam hLam A c J (P.time + T))
  have : ∀ n, IsFiniteMeasure (tm n) := fun n =>
    enlarged_terminalPiece_isFiniteMeasure hH hLE hlam hLam A c J P.time (P.time + T)
      P le_rfl hPT n
  have hmTerminal := enlarged_active_terminal_mass_le_one hH hLE hlam hLam A c J
    P.time (P.time + T) P ⟨le_rfl, hPT, hv⟩ hJ N
  have he := ENNReal.toReal_mono ENNReal.one_ne_top hmTerminal
  change ((∑ n ∈ range N, tm n) univ).toReal ≤ (1 : ENNReal).toReal at he
  rw [visit_partial_real_mass tm N univ MeasurableSet.univ, ENNReal.toReal_one] at he
  have ho := (enlargedActivePiece_partial_capacity_of_domination
    hH hLE hlam hLam A c J T P hT hbar N (enlarged_active_occupation_le_fullspace
      hH hLE hlam hLam A c J T hT P hv N)).trans hscale
  have hnum := hm.trans (add_le_add
    (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ 2 * Lam)))
  have heq : 2 * Lam * ((64 * c.r / lam) * (sqrt (2 * Lam) * R)) =
      (128 * Lam / lam * sqrt (2 * Lam)) * R * c.r := by ring
  rw [mul_one, heq] at hnum
  have hbound := enlarged_mass_arithmetic hr hR.le
    (by positivity : 0 ≤ 128 * Lam / lam * sqrt (2 * Lam)) hnum
  rw [← visit_partial_real_mass mu N univ MeasurableSet.univ] at hbound
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ univ) ?_).mpr hbound
  exact mul_nonneg (enlargedVisitMassConstant_pos hlam hLam).le (by positivity)


/-- The canonical total enlarged visit count is finite, including the initial atom. -/
theorem enlargedVisitStarts_isFiniteMeasure :
    IsFiniteMeasure (enlargedVisitStarts hH hLE hlam hLam A c J P.time (P.time + T) P) :=
  ⟨(enlargedVisitStarts_mass_le hH hLE hlam hLam A c J R T P
    hR hT hTR hbar hJ hvel).trans_lt ENNReal.ofReal_lt_top⟩
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
