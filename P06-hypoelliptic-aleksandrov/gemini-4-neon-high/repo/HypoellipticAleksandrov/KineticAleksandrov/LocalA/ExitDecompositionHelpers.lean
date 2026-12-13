module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.MassRepresentationMass
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.StraightenedCoefficients
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundarySolutionRegularity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus
import Mathlib.MeasureTheory.Measure.GiryMonad
import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.Assembly
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierSet

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE
open TheoremA HypoellipticAleksandrov
open MeasureTheory Parabolic SectionTwo Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B) (v₀ : Vec d)

section
open scoped CompactlySupported
/-- The physical pole conversion is continuous on the valid starting-state fiber. -/
theorem continuous_ballStatePoint {d : ℕ} (s : ℝ) (v₀ : Vec d) (R : ℝ) :
    Continuous (fun w : EvolutionState (euclideanBall v₀ R) (fun _ => 0) s =>
      (ballStateStart s w).1) :=
  KineticPoint.continuous_mk continuous_const continuous_subtype_val.snd
    continuous_subtype_val.fst

variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- The uniquely characterized exit measure depends measurably on its valid fixed-time pole. -/
theorem measurable_ballExitRaw_fixedTime (s T : ℝ) (hsT : s < T) :
    Measurable (fun w : EvolutionState (euclideanBall v₀ R) (fun _ => 0) s =>
      ballExitRaw hH hLE hd hlam hLam B hB v₀ hR (ballStateStart s w) ⟨T, hsT⟩) := by
  let μ (w : EvolutionState (euclideanBall v₀ R) (fun _ => 0) s) :=
    ballExitRaw hH hLE hd hlam hLam B hB v₀ hR (ballStateStart s w) ⟨T, hsT⟩
  let H := KineticPoint.homeomorphProd d
  let ν (w : EvolutionState (euclideanBall v₀ R) (fun _ => 0) s) := (μ w).map H
  have hm (w) : ν w univ ≤ 1 := by
    dsimp only [ν]
    rw [Measure.map_apply H.measurable MeasurableSet.univ, preimage_univ]
    exact (ballExitRaw_mass hH hLE hd hlam hLam B hB v₀ hR _ _).le
  have ht (f : C_c(ℝ × Vec d × Vec d, ℝ))
      (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Measurable (fun w => ∫ x, f x ∂ν w) := by
    let F : boundaryProbeSubmodule d := ⟨f, hf, f.hasCompactSupport⟩
    obtain ⟨hφ, _, hc⟩ := boundaryProbePhysical_regular F
    let φ := boundaryProbePhysical F
    have heq : (fun w => ∫ x, f x ∂ν w) = fun w =>
        ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR s T φ
          (ballStateStart s w).1 := by
      funext w
      dsimp only [ν]
      have hfm : AEStronglyMeasurable (fun x => f x) ((μ w).map H) :=
        f.continuous.measurable.aestronglyMeasurable
      exact (integral_map H.measurable.aemeasurable hfm).trans
        ((ballExitRaw_spec hH hLE hd hlam hLam B hB v₀ hR _ _).2.2 φ hφ hc)
    rw [heq]
    have he := (ballBoundarySolution_smooth_traces hH hLE hd hlam hLam B hB v₀ hR
      s T hsT φ hφ hc).2.2.1
    exact (he.comp_continuous (continuous_ballStatePoint s v₀ R)
      (fun w => ⟨le_rfl, hsT.le, subset_closure (ball_state_velocity_mem s w)⟩)).measurable
  have hν := measurable_measure_family_of_smooth_tests ν hm ht
  have hh := (Measure.measurable_map H.symm H.symm.measurable).comp hν
  have heq : (fun w => (ν w).map H.symm) = μ := by
    funext w
    dsimp only [ν]
    rw [Measure.map_map H.symm.measurable H.measurable]
    have hid : H.symm ∘ H = (id : KineticPoint d → KineticPoint d) :=
      funext H.symm_apply_apply
    rw [hid, Measure.map_id]
  change Measurable (fun w => (ν w).map H.symm) at hh
  rwa [heq] at hh

/-- The later ambient exit measures form a genuine measurable kernel on valid states. -/
def ballBoundaryKernel (s T : ℝ) (hsT : s < T) :
    ProbabilityTheory.Kernel (EvolutionState (euclideanBall v₀ R) (fun _ => 0) s)
      (KineticPoint d) :=
  ⟨fun w => ballExitRaw hH hLE hd hlam hLam B hB v₀ hR (ballStateStart s w) ⟨T, hsT⟩,
    measurable_ballExitRaw_fixedTime hH hLE hd hlam hLam B hB v₀ hR s T hsT⟩

/-- Every actual later exit kernel is Markov, with mass established by representation. -/
instance ballBoundaryKernel_isMarkov (s T : ℝ) (hsT : s < T) :
    ProbabilityTheory.IsMarkovKernel
      (ballBoundaryKernel hH hLE hd hlam hLam B hB v₀ hR s T hsT) where
  isProbabilityMeasure w :=
    ⟨ballExitRaw_mass hH hLE hd hlam hLam B hB v₀ hR (ballStateStart s w) ⟨T, hsT⟩⟩
end

section
open TheoremA
section
variable {d : ℕ} {a b T R : ℝ} (hab : a ≤ b) (v₀ : Vec d)
include hab

/-- Increasing the lower time endpoint shrinks the open strip. -/
theorem localStrip_lower_subset :
    localStrip b T v₀ R ⊆ localStrip a T v₀ R :=
  fun _ h => ⟨hab.trans_lt h.1, h.2⟩

/-- Increasing the lower time endpoint shrinks the closed strip. -/
theorem localClosedStrip_lower_subset :
    localClosedStrip b T v₀ R ⊆ localClosedStrip a T v₀ R :=
  fun _ h => ⟨hab.trans h.1, h.2⟩

/-- The later terminal and lateral traces are contained in the earlier trace. -/
theorem localTrace_lower_subset :
    localTrace b T v₀ R ⊆ localTrace a T v₀ R := by
  intro Q hQ
  rcases hQ with hQ | hQ
  · exact Or.inl hQ
  · exact Or.inr ⟨hab.trans hQ.1, hQ.2⟩

end

variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- Boundary solutions with identical terminal time and data agree on their common strip. -/
theorem ballBoundarySolution_lowerTime_eq (a b T : ℝ) (hab : a ≤ b) (hbT : b < T)
    (φ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm))
    (hc : HasCompactSupport φ) :
    EqOn (ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T φ)
      (ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR b T φ)
      (localClosedStrip b T v₀ R) := by
  have haT := hab.trans_lt hbT
  let u := ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T φ
  let v := ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR b T φ
  have hu := ballBoundarySolution_smooth_traces hH hLE hd hlam hLam B hB v₀ hR
    a T haT φ hφ hc
  have hv := ballBoundarySolution_smooth_traces hH hLE hd hlam hLam B hB v₀ hR
    b T hbT φ hφ hc
  have hsub := localStrip_lower_subset (T := T) (R := R) hab v₀
  have hcl := localClosedStrip_lower_subset (T := T) (R := R) hab v₀
  obtain ⟨M, hM⟩ := ballBoundarySolution_bounded hH hLE hd hlam hLam B hB v₀ hR
    a T haT φ hφ hc
  have he := mass_homogeneous_abs_weighted B hB b T hbT v₀ R u v
    (hu.1.mono (image_mono hsub)) hv.1
    (fun Q hQ => hu.2.1 Q (hsub hQ)) hv.2.1
    (hu.2.2.1.mono hcl) hv.2.2.1 ⟨M, fun Q hQ => hM Q (hcl hQ)⟩
    (ballBoundarySolution_bounded hH hLE hd hlam hLam B hB v₀ hR b T hbT φ hφ hc)
    0 le_rfl (fun Q hQ => by
      dsimp only [u, v]
      rw [hu.2.2.2 (localTrace_lower_subset hab v₀ hQ), hv.2.2.2 hQ]
      simp)
  intro Q hQ
  have h := he Q hQ
  have hz : |u Q - v Q| = 0 := le_antisymm (by simpa only [zero_mul] using h)
    (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

/-- Compact boundary tests can be evaluated on the shorter strip using the genuine solution. -/
theorem ballExit_smooth_short_strip_representation
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (H : {t : ℝ // P.1.time < t ∧ t < T.1})
    (φ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm))
    (hc : HasCompactSupport φ) :
    (∫ Q, φ Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T) =
      ∫ Q, ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR P.1.time T.1 φ Q
        ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P ⟨H.1, H.2.1⟩ := by
  let u := ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR P.1.time T.1 φ
  have hu := ballBoundarySolution_smooth_traces hH hLE hd hlam hLam B hB v₀ hR
    P.1.time T.1 T.2 φ hφ hc
  have hs : localStrip P.1.time H.1 v₀ R ⊆ localStrip P.1.time T.1 v₀ R :=
    fun Q hQ => ⟨hQ.1, hQ.2.1.trans H.2.2, hQ.2.2⟩
  have hcl : localClosedStrip P.1.time H.1 v₀ R ⊆
      localClosedStrip P.1.time T.1 v₀ R :=
    fun Q hQ => ⟨hQ.1, hQ.2.1.trans H.2.2.le, hQ.2.2⟩
  obtain ⟨M, hM⟩ := ballBoundarySolution_bounded hH hLE hd hlam hLam B hB v₀ hR
    P.1.time T.1 T.2 φ hφ hc
  have hr := isKineticC112On_of_contDiffOn (isOpen_localStrip P.1.time H.1 v₀ R)
    (boundary_physical_smooth_to_native (hu.1.mono (image_mono hs)))
  exact ((ballExitRaw_spec hH hLE hd hlam hLam B hB v₀ hR P T).2.2 φ hφ hc).trans
    (ballExit_represents hH hLE hd hlam hLam B hB v₀ hR P ⟨H.1, H.2.1⟩ u
      (hu.2.2.1.mono hcl) hr ⟨M, fun Q hQ => hM Q (hcl hQ)⟩
      (fun Q hQ => hu.2.1 Q (hs hQ)))
end

section
variable {d : ℕ} {a T R : ℝ} {v₀ : Vec d} {Q : KineticPoint d}

/-- Swapping physical coordinates maps the local closed strip into the past closed cylinder. -/
theorem exit_closed_into_past (hQ : Q ∈ localClosedStrip a T v₀ R) :
    sectionTwoPoint Q ∈ evolutionPastClosedCylinder (euclideanBall v₀ R)
      (fun _ => 0) T := by
  exact ⟨hQ.2.1, by simpa only [sectionTwoPoint, movingDomain_ball_zero] using hQ.2.2⟩

/-- Swapping physical coordinates maps the open strip into the genuine past interior. -/
theorem exit_open_into_past (hQ : Q ∈ localStrip a T v₀ R) :
    sectionTwoPoint Q ∈ evolutionPastOpenCylinder (euclideanBall v₀ R)
      (fun _ => 0) T := by
  exact ⟨hQ.2.1, by simpa only [sectionTwoPoint, movingDomain_ball_zero] using hQ.2.2⟩

end

/-- A genuine classical terminal solution retains all local physical regularity and bounds. -/
theorem exit_terminal_physical_regular {d : ℕ} (B : CoefficientField d)
    {a T R : ℝ} {v₀ : Vec d}
    (F : BoundedBorel (EvolutionAmbientState d)) (u : KineticPoint d → ℝ)
    (hu : IsClassicalTerminalSolution (euclideanBall v₀ R) (fun _ => 0)
      (zIndependentCoefficient B) (identityDrift d) T F u) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      ((u ∘ sectionTwoPoint) ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' localStrip a T v₀ R) ∧
    ContinuousOn (u ∘ sectionTwoPoint) (localClosedStrip a T v₀ R) ∧
    (∃ M : ℝ, ∀ Q ∈ localClosedStrip a T v₀ R, |u (sectionTwoPoint Q)| ≤ M) ∧
    ∀ Q ∈ localStrip a T v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B) (u ∘ sectionTwoPoint) Q = 0 := by
  have hswap : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Vec d × Vec d => (q.1, q.2.2, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst)
  have hm : MapsTo (fun q : ℝ × Vec d × Vec d => (q.1, q.2.2, q.2.1))
      ((KineticPoint.equivProd d) '' localStrip a T v₀ R)
      (evolutionPastInteriorRaw (euclideanBall v₀ R) (fun _ => 0) T) := by
    rintro q ⟨Q, hQ, rfl⟩
    change Q.time < T ∧ Q.velocity ∈ movingDomain (euclideanBall v₀ R)
      (fun _ => 0) Q.time
    exact ⟨hQ.2.1, by simpa only [movingDomain_ball_zero] using hQ.2.2⟩
  refine ⟨hu.2.2.1.comp hswap.contDiffOn hm, ?_, ?_, ?_⟩
  · exact hu.2.1.comp (continuous_sectionTwoPoint d).continuousOn
      (fun Q hQ => exit_closed_into_past hQ)
  · obtain ⟨M, _, hM⟩ := hu.1
    exact ⟨M, fun Q hQ => hM _ (exit_closed_into_past hQ)⟩
  · intro Q hQ
    rw [forwardKineticOperator_eq_lop_identity]
    change transportedForwardOperator (zIndependentCoefficient B) (identityDrift d)
      ((u ∘ sectionTwoPoint) ∘ sectionTwoPoint) (sectionTwoPoint Q) = 0
    have heq : (u ∘ sectionTwoPoint) ∘ sectionTwoPoint = u := by
      funext p
      rfl
    rw [heq]
    exact hu.2.2.2.1 _ (exit_open_into_past hQ)

/-- The valid query corresponding to physical starting and terminal times. -/
def ballEvolutionQuery {d : ℕ} {v₀ : Vec d} {R : ℝ}
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}) :
    EvolutionQuery (euclideanBall v₀ R) (fun _ => 0) :=
  evolutionQueryOfState _ _ P.1.time T.1 T.2.le (ballStartState P)

/-- The physical ball transition is the master measure at its literal valid query.
Terminal states retain the evolution coordinate order (velocity, position). -/
def ballTransition (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement) {d : ℕ} (hd : 1 ≤ d)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}) :
    Measure (EvolutionAmbientState d) :=
  (localBallKernel hH hLE hd hlam hLam B hB v₀ hR).master (ballEvolutionQuery P T)

section
variable {R : ℝ} (hR : 0 < R)

/-- The actual uniquely chosen ball kernel inherits the proved full marginal bundle. -/
theorem localBallKernel_marginal :
    HasParabolicMarginalBundle (euclideanBall v₀ R) (fun _ => 0)
      (isOpen_euclideanBall v₀ R).measurableSet (zIndependentCoefficient B)
      (localBallKernel hH hLE hd hlam hLam B hB v₀ hR) := by
  obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  have hb := identityDrift_bounds d
  obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, -, hpar⟩ :=
    exists_terminalEvolution_of_classical hLE hH d hd lam Lam 1 1 hlam hLam
      one_pos le_rfl (euclideanBall v₀ R) (fun _ => 0)
      (zIndependentCoefficient B) (identityDrift d) (localBall_admissible v₀ hR)
      (zeroCurve_piecewiseC1 d) hBs hBsym hBell (identityDrift_smooth d) hb.1 hb.2
  have hreal : RealizesTerminalEvolution (euclideanBall v₀ R) (fun _ => 0)
      (isOpen_euclideanBall v₀ R).measurableSet
      (zIndependentCoefficient B) (identityDrift d) S K := ⟨hc, hi, he, hcomp⟩
  have hk := congrArg Prod.snd
    (localBallEvolution_unique hH hLE hd hlam hLam B hB v₀ hR (S, K) hreal)
  change K = localBallKernel hH hLE hd hlam hLam B hB v₀ hR at hk
  exact hk ▸ hpar

/-- First marginal mass equals joint terminal mass at every physical starting position. -/
theorem ballTransition_mass_eq_marginal
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}) :
    (ballTransition hH hLE hd hlam hLam B hB v₀ hR P T).real univ =
      (parabolicMarginalKernel (localBallKernel hH hLE hd hlam hLam B hB v₀ hR)
        (isOpen_euclideanBall v₀ R).measurableSet P.1.time T.1 T.2.le
        ⟨P.1.velocity, by simpa only [movingDomain_ball_zero] using P.2⟩).real univ := by
  let K := localBallKernel hH hLE hd hlam hLam B hB v₀ hR
  let hD := (isOpen_euclideanBall v₀ R).measurableSet
  obtain ⟨Q, hfirst, _⟩ := localBallKernel_marginal hH hLE hd hlam hLam B hB v₀ hR
    (fun _ _ _ _ => rfl)
  rw [Measure.real, Measure.real, hfirst _ _ _ _ P.1.position]
  have hm := K.map_fiberFirstMarginal_eq_firstMarginal hD P.1.time T.1 T.2.le
    (ballStartState P)
  have huniv := congrArg (fun μ : Measure (Vec d) => μ univ) hm
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ, K.firstMarginal_apply _ _ MeasurableSet.univ] at huniv
  exact congrArg ENNReal.toReal huniv.symm

end

section
open TheoremA
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- Terminal interior probes see exactly the actual valid-state transition measure. -/
theorem ballExit_terminal_probe_identity
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (F : BoundedBorel (EvolutionAmbientState d))
    (hF : IsSmoothCompactTerminalDatum (euclideanBall v₀ R) (fun _ => 0) T.1 F) :
    (∫ Q, F (Q.velocity, Q.position)
      ∂(ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T).restrict
        {Q | Q.velocity ∈ euclideanBall v₀ R}) =
      ∫ w, F w.1 ∂(localBallKernel hH hLE hd hlam hLam B hB v₀ hR).fiberKernel
        (isOpen_euclideanBall v₀ R).measurableSet P.1.time T.1 T.2.le
        (ballStartState P) := by
  have hreal := localBallEvolution_realizes hH hLE hd hlam hLam B hB v₀ hR
  obtain ⟨u, hu, hval, _⟩ := hreal.1 T.1 F hF
  have hur := exit_terminal_physical_regular (a := P.1.time) B F u hu
  have hi := ballExit_represents hH hLE hd hlam hLam B hB v₀ hR P T
    (u ∘ sectionTwoPoint) hur.2.1
    (isKineticC112On_of_contDiffOn (isOpen_localStrip _ _ _ _)
      (boundary_physical_smooth_to_native hur.1)) hur.2.2.1 hur.2.2.2
  have hside : MeasurableSet {Q : KineticPoint d | Q.velocity ∈ euclideanBall v₀ R} :=
    (isOpen_euclideanBall v₀ R).measurableSet.preimage
      continuous_velocity.measurable
  have heq : (u ∘ sectionTwoPoint) =ᵐ[ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T]
      ({Q | Q.velocity ∈ euclideanBall v₀ R}.indicator
        (fun Q => F (Q.velocity, Q.position))) := by
    filter_upwards [ballExitRaw_ae_trace hH hLE hd hlam hLam B hB v₀ hR P T] with Q hQ
    by_cases hv : Q.velocity ∈ euclideanBall v₀ R
    · rw [indicator_of_mem (show Q ∈ {Q | Q.velocity ∈ euclideanBall v₀ R} from hv)]
      rcases hQ with hQ | hQ
      · exact hu.2.2.2.2.1 _ ⟨hQ.1, by
          simpa only [sectionTwoPoint, movingDomain_ball_zero] using hQ.2⟩
      · exact False.elim ((mem_interior_iff_notMem_frontier hv).mp
          ((isOpen_euclideanBall v₀ R).interior_eq.symm ▸ hv) hQ.2.2)
    · rw [indicator_of_notMem
        (show Q ∉ {Q | Q.velocity ∈ euclideanBall v₀ R} from hv)]
      have hl : Q.velocity ∈ frontier (euclideanBall v₀ R) := by
        rcases hQ with hQ | hQ
        · exact ⟨hQ.2, by
            simpa only [(isOpen_euclideanBall v₀ R).interior_eq] using hv⟩
        · exact hQ.2.2
      have ht : Q.time ≤ T.1 := by rcases hQ with hQ | hQ <;> grind
      exact hu.2.2.2.2.2 _ ⟨ht, by
        simpa only [sectionTwoPoint, movingDomain_ball_zero] using hl⟩
  rw [← integral_indicator hside]
  rw [← integral_congr_ae heq, ← hi]
  exact (hval P.1.time T.2.le (ballStartState P)).trans
    (hreal.2.1 P.1.time T.1 T.2.le (ballStartState P) (terminalStateDatum F))
end

section
/-- The terminal evolution state retains velocity first and physical position second. -/
def exitStateCoordinates {d : ℕ} (Q : KineticPoint d) : EvolutionAmbientState d :=
  (Q.velocity, Q.position)

/-- The actual state-coordinate projection is continuous. -/
theorem continuous_exitStateCoordinates {d : ℕ} :
    Continuous (exitStateCoordinates (d := d)) :=
  continuous_velocity.prodMk continuous_position

variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- The terminal interior part of the actual exit measure is precisely the killed transition. -/
theorem ballExit_terminal_interior_map (P : LocalBallStart v₀ R)
    (T : {t : ℝ // P.1.time < t}) :
    Measure.map exitStateCoordinates
      ((ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T).restrict
        {Q | Q.velocity ∈ euclideanBall v₀ R}) =
      ballTransition hH hLE hd hlam hLam B hB v₀ hR P T := by
  let μ := ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T
  let S : Set (KineticPoint d) := {Q | Q.velocity ∈ euclideanBall v₀ R}
  let U := evolutionStateSet (euclideanBall v₀ R) (fun _ => 0) T.1
  let ν := (μ.restrict S).map exitStateCoordinates
  let K := localBallKernel hH hLE hd hlam hLam B hB v₀ hR
  let ρ := ballTransition hH hLE hd hlam hLam B hB v₀ hR P T
  have : IsFiniteMeasure ρ := ⟨(K.mass_le_one (ballEvolutionQuery P T)).trans_lt
    ENNReal.one_lt_top⟩
  have hSm :=
    (isOpen_euclideanBall v₀ R).measurableSet.preimage continuous_velocity.measurable
  have hU : IsOpen U := by
    simpa only [U, evolutionStateSet, movingDomain_ball_zero] using
      (isOpen_euclideanBall v₀ R).prod isOpen_univ
  have hν : ν.restrict U = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff continuous_exitStateCoordinates.measurable.aemeasurable
      hU.measurableSet).mpr
    filter_upwards [ae_restrict_mem hSm] with Q hQ
    exact ⟨by simpa only [movingDomain_ball_zero, exitStateCoordinates, S, mem_ofPred_eq] using hQ,
      mem_univ _⟩
  have hρ := K.terminal_support (ballEvolutionQuery P T)
  have heq (f : EvolutionAmbientState d → ℝ) (hfs : ContDiff ℝ (⊤ : ℕ∞) f)
      (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U) :
      (∫ x, f x ∂ν) = ∫ x, f x ∂ρ := by
    obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hfs.continuous
    let F : BoundedBorel (EvolutionAmbientState d) :=
      ⟨f, hfs.continuous.measurable,
        ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩⟩
    have hF : IsSmoothCompactTerminalDatum (euclideanBall v₀ R)
        (fun _ => 0) T.1 F := ⟨hfs, hfc, hfU⟩
    have hi := ballExit_terminal_probe_identity hH hLE hd hlam hLam B hB v₀ hR P T F hF
    have hmn := integral_map (μ := μ.restrict S) (f := f)
      continuous_exitStateCoordinates.measurable.aemeasurable
      hfs.continuous.measurable.aestronglyMeasurable
    have hmr := integral_map (μ := K.fiberKernel
      (isOpen_euclideanBall v₀ R).measurableSet P.1.time T.1 T.2.le
      (ballStartState P)) (f := f) measurable_subtype_coe.aemeasurable
      hfs.continuous.measurable.aestronglyMeasurable
    rw [K.map_fiberKernel_eq_master (isOpen_euclideanBall v₀ R).measurableSet
      P.1.time T.1 T.2.le (ballStartState P)] at hmr
    exact hmn.trans (hi.trans hmr.symm)
  exact le_antisymm
    (measure_le_of_smooth_integral_le hU hν (fun f hs hc hf _ => (heq f hs hc hf).le))
    (measure_le_of_smooth_integral_le hU hρ (fun f hs hc hf _ => (heq f hs hc hf).symm.le))

/-- The physical terminal interior measure is the map of the actual valid terminal fiber. -/
theorem ballExit_terminal_interior_eq_map (P : LocalBallStart v₀ R)
    (T : {t : ℝ // P.1.time < t}) :
    (ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T).restrict
      {Q | Q.velocity ∈ euclideanBall v₀ R} =
    Measure.map (fun w : EvolutionState (euclideanBall v₀ R) (fun _ => 0) T.1 =>
      (ballStateStart T.1 w).1)
      ((localBallKernel hH hLE hd hlam hLam B hB v₀ hR).fiberKernel
        (isOpen_euclideanBall v₀ R).measurableSet P.1.time T.1 T.2.le
        (ballStartState P)) := by
  let μ := ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T
  let S : Set (KineticPoint d) := {Q | Q.velocity ∈ euclideanBall v₀ R}
  let j : EvolutionAmbientState d → KineticPoint d := fun w => ⟨T.1, w.2, w.1⟩
  have hj : Measurable j :=
    (KineticPoint.continuous_mk continuous_const continuous_snd continuous_fst).measurable
  have hSm : MeasurableSet S :=
    (isOpen_euclideanBall v₀ R).measurableSet.preimage continuous_velocity.measurable
  have ht : ∀ᵐ Q ∂μ.restrict S, Q.time = T.1 := by
    filter_upwards [ae_restrict_mem hSm,
      ae_restrict_of_ae (ballExitRaw_ae_trace hH hLE hd hlam hLam B hB v₀ hR P T)]
      with Q hv hQ
    change Q.velocity ∈ euclideanBall v₀ R at hv
    rcases hQ with hQ | hQ
    · exact hQ.1
    · exact False.elim ((mem_interior_iff_notMem_frontier hv).mp
        ((isOpen_euclideanBall v₀ R).interior_eq.symm ▸ hv) hQ.2.2)
  have hmap : (μ.restrict S).map (j ∘ exitStateCoordinates) = μ.restrict S := by
    have heq : j ∘ exitStateCoordinates =ᵐ[μ.restrict S] id := by
      filter_upwards [ht] with Q hQ
      apply KineticPoint.ext
      · exact hQ.symm
      · rfl
      · rfl
    rw [Measure.map_congr heq, Measure.map_id]
  have hid := congrArg (Measure.map j)
    (ballExit_terminal_interior_map hH hLE hd hlam hLam B hB v₀ hR P T)
  rw [Measure.map_map hj continuous_exitStateCoordinates.measurable, hmap] at hid
  dsimp only [ballTransition, ballEvolutionQuery] at hid
  rw [← MovingFiberKernel.map_fiberKernel_eq_master
    (localBallKernel hH hLE hd hlam hLam B hB v₀ hR)
    (isOpen_euclideanBall v₀ R).measurableSet P.1.time T.1 T.2.le
    (ballStartState P), Measure.map_map hj measurable_subtype_coe] at hid
  exact hid
end

/-- The killed kernel has the same centered Euclidean propagation cone as the exit measure. -/
theorem ballTransition_cone {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}) :
    ∀ᵐ w ∂ballTransition hH hLE hd hlam hLam B hB v₀ hR P T,
      vecEuclideanNorm (w.2 - P.1.position - (T.1 - P.1.time) • v₀) ≤
        R * (T.1 - P.1.time) := by
  let S : Set (KineticPoint d) := {Q | Q.velocity ∈ euclideanBall v₀ R}
  have hS :=
    (isOpen_euclideanBall v₀ R).measurableSet.preimage continuous_velocity.measurable
  rw [← ballExit_terminal_interior_map hH hLE hd hlam hLam B hB v₀ hR P T]
  apply (ae_map_iff continuous_exitStateCoordinates.measurable.aemeasurable
    (isClosed_le (continuous_vecEuclideanNorm.comp
      ((continuous_snd.sub continuous_const).sub continuous_const))
      continuous_const).measurableSet).mpr
  filter_upwards [ae_restrict_mem hS,
    ae_restrict_of_ae (ballExitRaw_cone hH hLE hd hlam hLam B hB v₀ hR P T),
    ae_restrict_of_ae (ballExitRaw_ae_trace hH hLE hd hlam hLam B hB v₀ hR P T)]
    with Q hv hcone hQ
  change Q.velocity ∈ euclideanBall v₀ R at hv
  have ht : Q.time = T.1 := by
    rcases hQ with hQ | hQ
    · exact hQ.1
    · exact False.elim ((mem_interior_iff_notMem_frontier hv).mp
        ((isOpen_euclideanBall v₀ R).interior_eq.symm ▸ hv) hQ.2.2)
  change vecEuclideanNorm (Q.position - P.1.position - (T.1 - P.1.time) • v₀) ≤
    R * (T.1 - P.1.time)
  simpa only [ht] using hcone.2.2

section
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- Continuous bounded closed-strip data are integrable for the actual exit measure. -/
theorem ballExit_integrable_closed (P : LocalBallStart v₀ R)
    (T : {t : ℝ // P.1.time < t}) (u : KineticPoint d → ℝ)
    (hc : ContinuousOn u (localClosedStrip P.1.time T.1 v₀ R))
    (hb : ∃ M : ℝ, ∀ Q ∈ localClosedStrip P.1.time T.1 v₀ R, |u Q| ≤ M) :
    Integrable u (ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T) := by
  let μ := ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T
  have hclosed :=
    (ballExitRaw_ae_trace hH hLE hd hlam hLam B hB v₀ hR P T).mono
      (fun _ hQ => localTrace_subset_closed T.2.le v₀ R hQ)
  have hm := hc.aestronglyMeasurable (μ := μ)
    (isClosed_localClosedStrip P.1.time T.1 v₀ R).measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem hclosed] at hm
  obtain ⟨M, hM⟩ := hb
  apply Integrable.of_bound hm M
  filter_upwards [hclosed] with Q hQ
  simpa using hM Q hQ

/-- The complement of the open terminal velocities is exactly the lateral measure,
including the terminal velocity corner. -/
theorem ballExit_lateral_restrict (P : LocalBallStart v₀ R)
    (T : {t : ℝ // P.1.time < t}) :
    (ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T).restrict
      {Q | Q.velocity ∈ euclideanBall v₀ R}ᶜ =
    (ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T).restrict
      {Q | Q.velocity ∈ frontier (euclideanBall v₀ R)} := by
  apply Measure.restrict_congr_set
  filter_upwards [ballExitRaw_ae_trace hH hLE hd hlam hLam B hB v₀ hR P T] with Q hQ
  apply propext
  change (Q.velocity ∉ euclideanBall v₀ R) ↔
    Q.velocity ∈ frontier (euclideanBall v₀ R)
  have hcl : Q.velocity ∈ closure (euclideanBall v₀ R) := by
    rcases hQ with hQ | hQ
    · exact hQ.2
    · exact frontier_subset_closure hQ.2.2
  rw [frontier, mem_sdiff, (isOpen_euclideanBall v₀ R).interior_eq]
  exact ⟨fun h => ⟨hcl, h⟩, fun h => h.2⟩

/-- The terminal valid-state transition is finite, as established by the face identity. -/
instance ballExit_fiber_isFinite (P : LocalBallStart v₀ R)
    (T : {t : ℝ // P.1.time < t}) :
    IsFiniteMeasure ((localBallKernel hH hLE hd hlam hLam B hB v₀ hR).fiberKernel
      (isOpen_euclideanBall v₀ R).measurableSet P.1.time T.1 T.2.le
      (ballStartState P)) := by
  let κ := (localBallKernel hH hLE hd hlam hLam B hB v₀ hR).fiberKernel
    (isOpen_euclideanBall v₀ R).measurableSet P.1.time T.1 T.2.le (ballStartState P)
  have h := congrArg (fun μ : Measure (KineticPoint d) => μ univ)
    (ballExit_terminal_interior_eq_map hH hLE hd hlam hLam B hB v₀ hR P T)
  rw [Measure.map_apply (continuous_ballStatePoint T.1 v₀ R).measurable
    MeasurableSet.univ, preimage_univ] at h
  refine ⟨?_⟩
  rw [← h]
  exact measure_lt_top _ _
end

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
