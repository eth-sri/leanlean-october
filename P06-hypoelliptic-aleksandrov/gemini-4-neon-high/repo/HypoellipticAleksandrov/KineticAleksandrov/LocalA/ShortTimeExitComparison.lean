module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ExitDecompositionHelpers
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.MassRepresentationMass
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundarySolutionRegularity
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.MinorantScaling
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.MaxPrinciple
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundaryFunctional
import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE
open Filter TheoremA HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.KineticAleksandrov.Decay
open scoped Topology
open MeasureTheory Set

section
open SectionTwo Parabolic
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- Smooth tests split into the literal lateral part and the actual later exit kernel. -/
theorem ballExit_smooth_short_strip_decomposition
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (H : {t : ℝ // P.1.time < t ∧ t < T.1})
    (φ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm))
    (hc : HasCompactSupport φ) :
    (∫ Q, φ Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T) =
      (∫ Q in {Q | Q.velocity ∈ frontier (euclideanBall v₀ R)},
        φ Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P ⟨H.1, H.2.1⟩) +
      ∫ w, (∫ Q, φ Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR
        (ballStateStart H.1 w) ⟨T.1, H.2.2⟩)
        ∂(localBallKernel hH hLE hd hlam hLam B hB v₀ hR).fiberKernel
          (isOpen_euclideanBall v₀ R).measurableSet P.1.time H.1 H.2.1.le
          (ballStartState P) := by
  let μ := ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P ⟨H.1, H.2.1⟩
  let u := ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR P.1.time T.1 φ
  let S : Set (KineticPoint d) := {Q | Q.velocity ∈ euclideanBall v₀ R}
  let L : Set (KineticPoint d) := {Q | Q.velocity ∈ frontier (euclideanBall v₀ R)}
  let κ := (localBallKernel hH hLE hd hlam hLam B hB v₀ hR).fiberKernel
    (isOpen_euclideanBall v₀ R).measurableSet P.1.time H.1 H.2.1.le (ballStartState P)
  let j (w : EvolutionState (euclideanBall v₀ R) (fun _ => 0) H.1) :=
    (ballStateStart H.1 w).1
  have hS : MeasurableSet S :=
    (isOpen_euclideanBall v₀ R).measurableSet.preimage continuous_velocity.measurable
  have hL : MeasurableSet L := isClosed_frontier.measurableSet.preimage
    continuous_velocity.measurable
  have hu := ballBoundarySolution_smooth_traces hH hLE hd hlam hLam B hB v₀ hR
    P.1.time T.1 T.2 φ hφ hc
  have hcl : localClosedStrip P.1.time H.1 v₀ R ⊆
      localClosedStrip P.1.time T.1 v₀ R :=
    fun Q hQ => ⟨hQ.1, hQ.2.1.trans H.2.2.le, hQ.2.2⟩
  obtain ⟨M, hM⟩ := ballBoundarySolution_bounded hH hLE hd hlam hLam B hB v₀ hR
    P.1.time T.1 T.2 φ hφ hc
  have hui := ballExit_integrable_closed hH hLE hd hlam hLam B hB v₀ hR
    P ⟨H.1, H.2.1⟩ u (hu.2.2.1.mono hcl) ⟨M, fun Q hQ => hM Q (hcl hQ)⟩
  have hlat : (∫ Q in Sᶜ, u Q ∂μ) = ∫ Q in L, φ Q ∂μ := by
    rw [ballExit_lateral_restrict hH hLE hd hlam hLam B hB v₀ hR P ⟨H.1, H.2.1⟩]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hL,
      ae_restrict_of_ae (ballExitRaw_ae_trace hH hLE hd hlam hLam B hB v₀ hR
        P ⟨H.1, H.2.1⟩)] with Q hv hQ
    have hQc := localTrace_subset_closed H.2.1.le v₀ R hQ
    exact hu.2.2.2 (Or.inr ⟨hQc.1, hQc.2.1.trans H.2.2.le, hv⟩)
  have hterminal : (∫ Q in S, u Q ∂μ) =
      ∫ w, (∫ Q, φ Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR
        (ballStateStart H.1 w) ⟨T.1, H.2.2⟩) ∂κ := by
    have hm := ballExit_terminal_interior_eq_map hH hLE hd hlam hLam B hB v₀ hR
      P ⟨H.1, H.2.1⟩
    have hum : AEStronglyMeasurable u (κ.map j) := by
      rw [← hm]
      exact hui.aestronglyMeasurable.restrict
    rw [hm, integral_map (continuous_ballStatePoint H.1 v₀ R).measurable.aemeasurable hum]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro w
    have hpoint : j w ∈ localClosedStrip H.1 T.1 v₀ R :=
      ⟨le_rfl, H.2.2.le, subset_closure (ball_state_velocity_mem H.1 w)⟩
    have heq := ballBoundarySolution_lowerTime_eq hH hLE hd hlam hLam B hB v₀ hR
      P.1.time H.1 T.1 H.2.1.le H.2.2 φ hφ hc hpoint
    exact heq.trans
      ((ballExitRaw_spec hH hLE hd hlam hLam B hB v₀ hR
        (ballStateStart H.1 w) ⟨T.1, H.2.2⟩).2.2 φ hφ hc).symm
  rw [ballExit_smooth_short_strip_representation hH hLE hd hlam hLam B hB v₀ hR
    P T H φ hφ hc, ← integral_add_compl hS hui, hlat, hterminal, add_comm]
end

section
open SectionTwo Parabolic
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

section
variable (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}) (H : {t : ℝ // P.1.time < t ∧ t < T.1})

/-- The genuine later exit mixture, with no values assigned to invalid velocity starts. -/
def ballExitRestart : Measure (KineticPoint d) :=
  ((localBallKernel hH hLE hd hlam hLam B hB v₀ hR).fiberKernel
    (isOpen_euclideanBall v₀ R).measurableSet P.1.time H.1 H.2.1.le
    (ballStartState P)).bind
      (ballBoundaryKernel hH hLE hd hlam hLam B hB v₀ hR H.1 T.1 H.2.2)

/-- The actual later mixture has exactly the terminal-interior mass of the shorter strip. -/
theorem ballExitRestart_mass :
    ballExitRestart hH hLE hd hlam hLam B hB v₀ hR P T H univ =
      ((localBallKernel hH hLE hd hlam hLam B hB v₀ hR).fiberKernel
        (isOpen_euclideanBall v₀ R).measurableSet P.1.time H.1 H.2.1.le
        (ballStartState P)) univ := by
  unfold ballExitRestart
  rw [Measure.bind_apply MeasurableSet.univ
    (ProbabilityTheory.Kernel.measurable _).aemeasurable]
  simp

end

/-- The genuine later-exit mixture is finite. -/
instance ballExitRestart_isFinite (P : LocalBallStart v₀ R)
    (T : {t : ℝ // P.1.time < t}) (H : {t : ℝ // P.1.time < t ∧ t < T.1}) :
    IsFiniteMeasure (ballExitRestart hH hLE hd hlam hLam B hB v₀ hR P T H) := by
  refine ⟨?_⟩
  rw [ballExitRestart_mass]
  exact @measure_lt_top _ _ _ (ballExit_fiber_isFinite hH hLE hd hlam hLam B hB v₀ hR
    P ⟨H.1, H.2.1⟩) univ

/-- Bounded measurable data obey Fubini for the actual later exit mixture. -/
theorem ballExitRestart_integral (P : LocalBallStart v₀ R)
    (T : {t : ℝ // P.1.time < t}) (H : {t : ℝ // P.1.time < t ∧ t < T.1})
    (g : KineticPoint d → ℝ) (hg : Measurable g)
    (hgb : ∃ M : ℝ, ∀ Q, |g Q| ≤ M) :
    (∫ Q, g Q ∂ballExitRestart hH hLE hd hlam hLam B hB v₀ hR P T H) =
      ∫ w, (∫ Q, g Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR
        (ballStateStart H.1 w) ⟨T.1, H.2.2⟩)
        ∂(localBallKernel hH hLE hd hlam hLam B hB v₀ hR).fiberKernel
          (isOpen_euclideanBall v₀ R).measurableSet P.1.time H.1 H.2.1.le
          (ballStartState P) := by
  have := ballExit_fiber_isFinite hH hLE hd hlam hLam B hB v₀ hR
    P ⟨H.1, H.2.1⟩
  obtain ⟨M, hM⟩ := hgb
  have hi : Integrable g (ballExitRestart hH hLE hd hlam hLam B hB v₀ hR P T H) :=
    Integrable.of_bound hg.aestronglyMeasurable M
      (Eventually.of_forall (fun Q => by simpa only [Real.norm_eq_abs] using hM Q))
  exact Autonomous.nested_integral_bind _ _
    (ProbabilityTheory.Kernel.measurable _) g hi
end

section
open SectionTwo Parabolic
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- Equality of the actual measures upgrades smooth tests to every bounded Borel test. -/
theorem ballExit_short_strip_measure_decomposition
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (H : {t : ℝ // P.1.time < t ∧ t < T.1}) :
    ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T =
      (ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P ⟨H.1, H.2.1⟩).restrict
        {Q | Q.velocity ∈ frontier (euclideanBall v₀ R)} +
      ballExitRestart hH hLE hd hlam hLam B hB v₀ hR P T H := by
  apply boundary_measure_ext
  intro φ hφ hc
  have hcont := boundary_probe_continuous φ hφ
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hcont
  have hb : ∃ M : ℝ, ∀ Q, |φ Q| ≤ M :=
    ⟨M, fun Q => by simpa only [Real.norm_eq_abs] using hM Q⟩
  rw [integral_add_measure (hcont.integrable_of_hasCompactSupport hc)
    (hcont.integrable_of_hasCompactSupport hc),
    ballExitRestart_integral hH hLE hd hlam hLam B hB v₀ hR P T H φ hcont.measurable hb]
  exact ballExit_smooth_short_strip_decomposition hH hLE hd hlam hLam B hB v₀ hR
    P T H φ hφ hc
end

/-- The terminal corner stays lateral, and its total mass is the precise killed loss. -/
theorem ballExit_lateral_mass
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}) :
    ((ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T).restrict
      {Q | Q.velocity ∈ frontier (euclideanBall v₀ R)}).real univ =
      1 - (ballTransition hH hLE hd hlam hLam B hB v₀ hR P T).real univ := by
  have hf : IsFiniteMeasure (ballTransition hH hLE hd hlam hLam B hB v₀ hR P T) :=
    ⟨((localBallKernel hH hLE hd hlam hLam B hB v₀ hR).mass_le_one
      (ballEvolutionQuery P T)).trans_lt ENNReal.one_lt_top⟩
  let μ := ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T
  let S : Set (KineticPoint d) := {Q | Q.velocity ∈ euclideanBall v₀ R}
  have hS : MeasurableSet S :=
    (isOpen_euclideanBall v₀ R).measurableSet.preimage continuous_velocity.measurable
  have ht := congrArg (fun ν : Measure (EvolutionAmbientState d) => ν univ)
    (ballExit_terminal_interior_map hH hLE hd hlam hLam B hB v₀ hR P T)
  rw [Measure.map_apply continuous_exitStateCoordinates.measurable MeasurableSet.univ,
    preimage_univ] at ht
  have ha := congrArg (fun ν : Measure (KineticPoint d) => ν univ)
    (Measure.restrict_add_restrict_compl hS (μ := μ))
  rw [Measure.add_apply, ht, ballExit_lateral_restrict hH hLE hd hlam hLam B hB v₀ hR P T,
    ballExitRaw_mass hH hLE hd hlam hLam B hB v₀ hR P T] at ha
  have hr := congrArg ENNReal.toReal ha
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_one] at hr
  change _ + _ = 1 at hr
  dsimp only [Measure.real]
  linarith only [hr]

/-- A cutoff constant on a position ball has zero transport defect inside that ball. -/
theorem localCutoffTransport_zero_of_one {d : ℕ} (Z₀ P : KineticPoint d)
    (χ : Vec d → ℝ) {r : ℝ}
    (hχ : ∀ x ∈ euclideanClosedBall 0 r, χ x = 1)
    (hx : relativePosition Z₀ P ∈ euclideanBall 0 r) :
    localCutoffTransport Z₀ χ P = 0 := by
  have he : χ =ᶠ[𝓝 (relativePosition Z₀ P)] (fun _ => (1 : ℝ)) := by
    filter_upwards [(isOpen_euclideanBall 0 r).mem_nhds hx] with x hx'
    exact hχ x (euclideanBall_subset_euclideanClosedBall _ _ hx')
  rw [localCutoffTransport, he.fderiv_eq, fderiv_const_apply, zero_apply]

/-- The exact cutoff interior ball contains the reached cone, with a strict margin. -/
theorem local_cone_cutoff_mem {d : ℕ} (Z₀ P Q : KineticPoint d)
    {R : ℝ} (hR : 0 < R)
    (hP : P ∈ forwardCylinder Z₀ (3 * R / 4) (by positivity))
    (htlo : P.time ≤ Q.time) (hthi : Q.time ≤ P.time + R ^ 2 / 8)
    (hcone : vecEuclideanNorm
      (Q.position - P.position - (Q.time - P.time) • Z₀.velocity) ≤
        R * (Q.time - P.time)) :
    relativePosition Z₀ Q ∈ euclideanBall 0 ((3 / 4 : ℝ) * R ^ 3) := by
  have hmargin := (local_cone_margins Z₀ P Q hR hP htlo hthi hcone).2.2
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)]
  simp only [sub_zero]
  nlinarith

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)

/-- The actual killed Green potential vanishes for the cutoff defect outside its cone. -/
theorem ballSourcePotential_local_cutoff_zero
    (Z₀ : KineticPoint d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart Z₀.velocity R)
    (hP : P.1 ∈ forwardCylinder Z₀ (3 * R / 4) (by positivity))
    (T : {t : ℝ // P.1.time < t}) (hT : T.1 - P.1.time = R ^ 2 / 8)
    (χ : Vec d → ℝ)
    (hχ : ∀ x ∈ euclideanClosedBall 0 ((3 / 4 : ℝ) * R ^ 3), χ x = 1)
    (u : KineticPoint d → ℝ) :
    ballSourcePotential hH hLE hd hlam hLam B hB Z₀.velocity hR P.1.time T.1
      ((localStrip P.1.time T.1 Z₀.velocity R).indicator
        (fun Q => localCutoffTransport Z₀ χ Q * u Q)) P.1 = 0 := by
  classical
  unfold ballSourcePotential duhamelPotential
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  have hvalid : (sectionTwoPoint P.1).time ≤ r ∧
      (sectionTwoPoint P.1).position ∈
        movingDomain (euclideanBall Z₀.velocity R) (fun _ => 0)
          (sectionTwoPoint P.1).time := by
    exact ⟨hr.1.le, (movingDomain_ball_zero _ _ _).symm ▸ P.2⟩
  rw [duhamelIntegrand, dite_eq_left hvalid]
  change (∫ w, (localStrip P.1.time T.1 Z₀.velocity R).indicator
    ((localStrip P.1.time T.1 Z₀.velocity R).indicator
      (fun Q => localCutoffTransport Z₀ χ Q * u Q))
        (⟨r, w.2, w.1⟩ : KineticPoint d)
    ∂ballTransition hH hLE hd hlam hLam B hB Z₀.velocity hR P ⟨r, hr.1⟩) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [ballTransition_cone hH hLE hd hlam hLam B hB Z₀.velocity hR
    P ⟨r, hr.1⟩] with w hw
  have ht : r ≤ P.1.time + R ^ 2 / 8 := by linarith only [hr.2, hT]
  have hx := local_cone_cutoff_mem Z₀ P.1 ⟨r, w.2, w.1⟩ hR hP hr.1.le ht hw
  have hz := localCutoffTransport_zero_of_one Z₀ ⟨r, w.2, w.1⟩ χ hχ hx
  by_cases hmem : (⟨r, w.2, w.1⟩ : KineticPoint d) ∈
      localStrip P.1.time T.1 Z₀.velocity R
  · rw [indicator_of_mem hmem, indicator_of_mem hmem, hz, zero_mul]
    rfl
  · rw [indicator_of_notMem hmem]
    rfl

/-- The actual velocity-ball exit measure represents the source's local solution class. -/
theorem local_cone_representation
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (Z₀ : KineticPoint d) (U : KineticPoint d → ℝ)
    (hUc : ContinuousOn U (closure (forwardCylinder Z₀ R hR)))
    (hUs : IsKineticC112On U (forwardCylinder Z₀ R hR))
    (hUe : ∀ Q ∈ forwardCylinder Z₀ R hR,
      forwardKineticOperator (ofTimeVelocityCoefficient B) U Q = 0)
    (P : LocalBallStart v₀ R) (hPv : v₀ = Z₀.velocity)
    (hP : P.1 ∈ forwardCylinder Z₀ (3 * R / 4) (by positivity))
    (T : {t : ℝ // P.1.time < t}) (hT : T.1 - P.1.time = R ^ 2 / 8) :
    U P.1 = ∫ Q, U Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T := by
  subst v₀
  obtain ⟨χ, hχ, _hχcompact, hs, _hχb, hχone⟩ := exists_local_position_cutoff (d := d) hR
  let V := localCutoffSolution Z₀ χ U
  let F := (localStrip P.1.time T.1 Z₀.velocity R).indicator
    (fun Q => localCutoffTransport Z₀ χ Q * U Q)
  have ha := hP.1
  have htop : T.1 < Z₀.time + R ^ 2 := by
    have hpt := hP.2.1
    nlinarith only [hpt, hT, sq_pos_of_pos hR]
  have hrel : Continuous (relativePosition Z₀) :=
    (continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const)
  have hVc := localCutoffSolution_continuousOn Z₀ hR ha.le htop.le U hUc χ hχ.continuous hs
  have hUb := localRepresentation_supported_mul_bounded Z₀ hR ha.le htop.le U hUc χ hs
    (localPositionCutoff Z₀ χ) (hχ.continuous.comp hrel)
    (fun Q hx => by
      change χ (relativePosition Z₀ Q) = 0
      exact image_eq_zero_of_notMem_tsupport hx)
  obtain ⟨L, _hL, hVb⟩ := hUb
  have hsm := mass_classical_homogeneous_smooth hH B hB
    (isOpen_forwardCylinder Z₀ R hR) U hUs hUe
  have hVs := localCutoffSolution_contDiffOn Z₀ hR ha htop U hsm χ hχ hs
  have hVr :=
    TheoremA.isKineticC112On_of_contDiffOn (isOpen_localStrip P.1.time T.1 Z₀.velocity R)
      (boundary_physical_smooth_to_native hVs)
  have hfc := localRepresentation_supported_mul_continuousOn Z₀ hR ha.le htop.le U hUc
    χ hs (localCutoffTransport Z₀ χ) (continuous_localCutoffTransport Z₀ hχ)
    (fun Q hx => localCutoffTransport_zero Z₀ Q χ hx)
  have hFm := localRepresentation_indicator_measurable _ _ _ _ _
    (hfc.mono (localStrip_subset_closed P.1.time T.1 Z₀.velocity R))
  obtain ⟨M, hM, hFb⟩ := localRepresentation_supported_mul_bounded Z₀ hR ha.le htop.le
    U hUc χ hs (localCutoffTransport Z₀ χ) (continuous_localCutoffTransport Z₀ hχ)
    (fun Q hx => localCutoffTransport_zero Z₀ Q χ hx)
  have hFe : ∀ Q ∈ localStrip P.1.time T.1 Z₀.velocity R,
      forwardKineticOperator (ofTimeVelocityCoefficient B) V Q = F Q := by
    intro Q hQ
    change forwardKineticOperator (ofTimeVelocityCoefficient B)
      (localCutoffSolution Z₀ χ U) Q =
      (localStrip P.1.time T.1 Z₀.velocity R).indicator
        (fun Q => localCutoffTransport Z₀ χ Q * U Q) Q
    rw [indicator_of_mem hQ]
    by_cases hx : relativePosition Z₀ Q ∈ tsupport χ
    · have houter : Q ∈ forwardCylinder Z₀ R hR :=
        ⟨ha.trans hQ.1, hQ.2.1.trans htop, hQ.2.2, hs hx⟩
      rw [localCutoffSolution_operator Z₀ _ hχ hUs houter, hUe Q houter,
        mul_zero, zero_add]
    · rw [localCutoffSolution_operator_zero Z₀ Q _ χ U hx,
        localCutoffTransport_zero Z₀ Q χ hx, zero_mul]
  have hFbound : ∀ Q ∈ localStrip P.1.time T.1 Z₀.velocity R, |F Q| ≤ M := by
    intro Q hQ
    change |(localStrip P.1.time T.1 Z₀.velocity R).indicator
      (fun Q => localCutoffTransport Z₀ χ Q * U Q) Q| ≤ M
    rw [indicator_of_mem hQ]
    exact hFb Q (localStrip_subset_closed _ _ _ _ hQ)
  have hid := localRepresentation_bounded_source_formula hH hLE hd hlam hLam B hB
    Z₀.velocity hR P T V hVr hVc ⟨L, hVb⟩ F hFm hFe M hM hFbound
  have hz := ballSourcePotential_local_cutoff_zero hH hLE hd hlam hLam B hB
    Z₀ hR P hP T hT χ hχone U
  change V P.1 + ballSourcePotential hH hLE hd hlam hLam B hB Z₀.velocity hR
    P.1.time T.1 F P.1 = _ at hid
  rw [hz, add_zero] at hid
  have hstart : V P.1 = U P.1 := by
    have hx := local_cone_cutoff_mem Z₀ P.1 P.1 hR hP le_rfl
      (by nlinarith only [sq_nonneg R]) (by
        have hz : vecEuclideanNorm (0 : Vec d) = 0 :=
          vecEuclideanNorm_eq_zero_iff.mpr rfl
        simp only [sub_self, zero_smul, hz, mul_zero]
        exact le_rfl)
    change χ (relativePosition Z₀ P.1) * U P.1 = U P.1
    rw [hχone _ (euclideanBall_subset_euclideanClosedBall _ _ hx), one_mul]
  rw [hstart] at hid
  refine hid.trans (integral_congr_ae ?_)
  filter_upwards [ballExitRaw_cone hH hLE hd hlam hLam B hB Z₀.velocity hR P T]
    with Q hQ
  have ht : Q.time ≤ P.1.time + R ^ 2 / 8 := by linarith only [hQ.2.1, hT]
  have hx := local_cone_cutoff_mem Z₀ P.1 Q hR hP hQ.1 ht hQ.2.2
  change χ (relativePosition Z₀ Q) * U Q = U Q
  rw [hχone _ (euclideanBall_subset_euclideanClosedBall _ _ hx), one_mul]

/-- The short-time exit cone lies in the closure of the original solution domain. -/
theorem ballExitRaw_local_outer
    (Z₀ : KineticPoint d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart Z₀.velocity R)
    (hP : P.1 ∈ forwardCylinder Z₀ (3 * R / 4) (by positivity))
    (T : {t : ℝ // P.1.time < t}) (hT : T.1 - P.1.time = R ^ 2 / 8) :
    ∀ᵐ Q ∂ballExitRaw hH hLE hd hlam hLam B hB Z₀.velocity hR P T,
      Q ∈ closure (forwardCylinder Z₀ R hR) := by
  have ht : T.1 ≤ Z₀.time + R ^ 2 := by
    have hp := hP.2.1
    nlinarith
  filter_upwards [ballExitRaw_cone hH hLE hd hlam hLam B hB Z₀.velocity hR P T,
    ballExitRaw_ae_trace hH hLE hd hlam hLam B hB Z₀.velocity hR P T] with Q hQ htr
  have hq := localTrace_subset_closed T.2.le Z₀.velocity R htr
  have hqt : Q.time ≤ P.1.time + R ^ 2 / 8 := by linarith only [hQ.2.1, hT]
  have hx := local_cone_cutoff_mem Z₀ P.1 Q hR hP hQ.1 hqt hQ.2.2
  apply local_closed_strip_mem_outer Z₀ Q hR hP.1.le ht hq
  apply euclideanBall_mono (by positivity)
    (by nlinarith only [pow_pos hR 3]) hx

end

section
variable {d : ℕ} (B : CoefficientField d)

private theorem lifted_operator
    (b : Vec d → Vec d) (V : TimeVelocity d → ℝ) (p : KineticPoint d) :
    transportedForwardOperator (zIndependentCoefficient B) b
      (fun q => V (q.time, q.position)) p = scalarParabolicOperator B 0 V
        (p.time, p.position) := by
  unfold transportedForwardOperator scalarParabolicOperator kineticTimeDerivative
    diffusedHessian scalarTimeDerivative scalarSpatialHessian kineticVelocityGradient
    scalarSpatialGradient kineticPositionGradient
  simp [classicalGradient, vecDot]

private theorem scalar_difference_operator
    (U V : TimeVelocity d → ℝ) (p : TimeVelocity d)
    (hUt : DifferentiableAt ℝ (fun t => U (t, p.2)) p.1)
    (hVt : DifferentiableAt ℝ (fun t => V (t, p.2)) p.1)
    (hUy : ContDiffAt ℝ 2 (fun y => U (p.1, y)) p.2)
    (hVy : ContDiffAt ℝ 2 (fun y => V (p.1, y)) p.2) :
    scalarParabolicOperator B 0 (fun q => U q - V q) p =
      scalarParabolicOperator B 0 U p - scalarParabolicOperator B 0 V p := by
  have htime := deriv_fun_sub hUt hVt
  have hhess : scalarSpatialHessian (fun q => U q - V q) p =
      scalarSpatialHessian U p - scalarSpatialHessian V p := by
    have hneg := sliceHessian_const_mul (-1) hVy
    have hadd := sliceHessian_add hUy ((contDiffAt_const (c := (-1 : ℝ))).mul hVy)
    have heq : (fun y => U (p.1, y) - V (p.1, y)) =
        (fun y => U (p.1, y) + (-1) * V (p.1, y)) := by
      funext y
      ring
    change sliceHessian (fun y => U (p.1, y) - V (p.1, y)) p.2 = _
    rw [heq, hadd, hneg]
    simp only [neg_one_smul, sub_eq_add_neg]
    rfl
  unfold scalarParabolicOperator scalarTimeDerivative
  rw [htime, hhess]
  simp only [matrixContraction, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib,
    Pi.zero_apply, vecDot, zero_mul, Finset.sum_const_zero, add_zero]
  ring

end

/-- A smooth subsolution lies below the supplied scalar terminal solution on a ball. -/
theorem ball_terminal_lower_comparison {d : ℕ} {lam Lam σ τ R : ℝ}
    (v₀ : Vec d) (hR : 0 < R) (hστ : σ < τ) (hlam : 0 < lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (F : BoundedBorel (Vec d)) (V U : TimeVelocity d → ℝ)
    (hV : ParabolicProbe.IsClassicalScalarTerminalSolution (euclideanBall v₀ R)
      stationary (zIndependentCoefficient B) τ F V)
    (hUc : ContinuousOn U (scalarParabolicClosedCylinder σ τ
      (euclideanBall v₀ R)))
    (hUj : ∀ p ∈ scalarParabolicOpenCylinder σ τ (euclideanBall v₀ R),
      ContDiffAt ℝ 2 U p)
    (hUs : ∀ p ∈ scalarParabolicOpenCylinder σ τ (euclideanBall v₀ R),
      0 ≤ scalarParabolicOperator B 0 U p)
    (hterm : ∀ v ∈ closure (euclideanBall v₀ R), U (τ, v) ≤ F v)
    (hlat : ∀ p ∈ scalarParabolicLateralFace σ τ (euclideanBall v₀ R),
      U p ≤ 0) :
    ∀ v ∈ closure (euclideanBall v₀ R), U (σ, v) ≤ V (σ, v) := by
  let J := euclideanBall v₀ R
  let W : KineticPoint d → ℝ := fun p => U (p.time, p.position) - V (p.time, p.position)
  let r := ![σ, τ]
  have hr : StrictMono r := (Fin.strictMono_iff_lt_succ).mpr (by
    intro i
    have hi := Fin.eq_zero i
    subst i
    exact hστ)
  have hopen : IsOpen (ParabolicProbe.scalarPastOpenCylinder J stationary τ) := by
    have he : ParabolicProbe.scalarPastOpenCylinder J stationary τ = Iio τ ×ˢ J := by
      ext p
      simp only [ParabolicProbe.scalarPastOpenCylinder, mem_ofPred_eq,
        movingDomain_stationary, mem_prod, mem_Iio]
    rw [he]
    exact isOpen_Iio.prod (isOpen_of_isAdmissibleEvolutionDomain (localBall_admissible v₀ hR))
  have hVc := hV.2.1
  have hVj : ∀ p ∈ scalarParabolicOpenCylinder σ τ J, ContDiffAt ℝ 2 V p := by
    intro p hp
    have hm : p ∈ ParabolicProbe.scalarPastOpenCylinder J stationary τ :=
      ⟨hp.1.2, by simpa only [movingDomain_stationary] using hp.2⟩
    exact ((hV.2.2.1 p hm).contDiffAt (hopen.mem_nhds hm)).of_le (by norm_num)
  have hmax : ∀ p ∈ maximumClosedTube J stationary σ τ, W p ≤ 0 := by
    apply movingDomain_maximumPrinciple (B := zIndependentCoefficient B)
      (drift := fun _ => 0) (Or.inl ⟨v₀, R, hR, rfl⟩) 0 r hr
    · exact continuous_const.continuousOn
    · have hc := hVc.comp (continuous_time.prodMk continuous_position).continuousOn
        (fun (p : KineticPoint d)
          (hp : p ∈ maximumClosedTube J stationary σ τ) => ⟨hp.1.2, hp.2⟩)
      exact (hUc.comp (continuous_time.prodMk continuous_position).continuousOn
        (fun (p : KineticPoint d)
          (hp : p ∈ maximumClosedTube J stationary σ τ) =>
          ⟨hp.1, by simpa only [movingDomain_stationary] using hp.2⟩)).sub hc
    · exact Or.inl (fun p _ z => rfl)
    · intro i p hp
      have hi := Fin.eq_zero i
      subst i
      have hm : (p.time, p.position) ∈ scalarParabolicOpenCylinder σ τ J :=
        ⟨hp.1, by simpa only [movingDomain_stationary] using hp.2⟩
      have hv := hVj _ hm
      have hu := hUj _ hm
      exact ⟨(hu.differentiableAt (by norm_num)).comp p.time (by fun_prop) |>.sub
        ((hv.differentiableAt (by norm_num)).comp p.time (by fun_prop)),
        (hu.comp p.position (contDiffAt_const.prodMk contDiffAt_id)).sub
          (hv.comp p.position (contDiffAt_const.prodMk contDiffAt_id)),
        differentiableAt_const (U (p.time, p.position) - V (p.time, p.position))⟩
    · intro i p hp
      exact (posDef_of_loewner_lower hlam (hB.2.2.2.2.1 p.time p.position)).posSemidef
    · intro i p hp
      have hi := Fin.eq_zero i
      subst i
      have hm : (p.time, p.position) ∈ scalarParabolicOpenCylinder σ τ J :=
        ⟨hp.1, by simpa only [movingDomain_stationary] using hp.2⟩
      have hv := hVj _ hm
      have hu := hUj _ hm
      change 0 ≤ transportedForwardOperator (zIndependentCoefficient B) (fun _ => 0)
        (fun q => U (q.time, q.position) - V (q.time, q.position)) p
      rw [lifted_operator B (fun _ => 0) (fun q => U q - V q) p,
        scalar_difference_operator B U V (p.time, p.position)
        ((hu.differentiableAt (by norm_num)).comp p.time (by fun_prop))
        ((hv.differentiableAt (by norm_num)).comp p.time (by fun_prop))
        (hu.comp p.position (contDiffAt_const.prodMk contDiffAt_id))
        (hv.comp p.position (contDiffAt_const.prodMk contDiffAt_id))]
      have hsol := hV.2.2.2.1 (p.time, p.position)
        ⟨hp.1.2, hp.2⟩
      change scalarParabolicOperator B 0 V (p.time, p.position) = 0 at hsol
      rw [hsol, sub_zero]
      exact hUs _ hm
    · intro p hp hpt
      have hptτ : p.time = τ := hpt
      have ht := hV.2.2.2.2.1 (p.time, p.position)
        ⟨hptτ, by simpa only [movingDomain_stationary] using hp.2⟩
      change U (p.time, p.position) - V (p.time, p.position) ≤ 0
      rw [ht]
      apply sub_nonpos.mpr
      rw [hpt]
      exact hterm _ (by simpa only [movingDomain_stationary] using hp.2)
    · intro p hp hfront
      have ht := hV.2.2.2.2.2 (p.time, p.position) ⟨hp.1.2, hfront⟩
      change U (p.time, p.position) - V (p.time, p.position) ≤ 0
      rw [ht, sub_zero]
      exact (hlat _ ⟨hp.1, by
        simpa only [movingDomain_stationary] using hfront⟩)
  intro v hv
  have he := hmax ⟨σ, v, 0⟩ ⟨⟨le_rfl, hστ.le⟩, by
    simpa only [movingDomain_stationary] using hv⟩
  exact sub_nonpos.mp he

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
