module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ExitDecompositionHelpers
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.FourierKernelsVariation
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.SpatialDerivativesBoundary
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.KilledFourierDefect
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.SpatialDerivativesDensity
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ShortTimeExitComparison
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ConeSupportOrder
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelEvolution
import HypoellipticAleksandrov.KineticAleksandrov.Decay.UnitBlock
import HypoellipticAleksandrov.KineticAleksandrov.Decay.FourierDecay
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.Assembly
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE Filter Real ENNReal Finset
open MeasureTheory Parabolic SectionTwo Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B) (v₀ : Vec d)

section
open HypoellipticAleksandrov Decay
/-- Full-space decay retains every physical starting position, with structural constants
chosen before the coefficient and the supplied realizing kernel. -/
theorem ballExit_full_fourier_decay
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (B : CoefficientField d), IsSectionTwoCoefficient lam Lam B →
      ∀ (S : TerminalOperatorFamily (wholeSpace d) (fun _ => 0))
        (K : MovingFiberKernel (wholeSpace d) (fun _ => 0)),
      RealizesTerminalEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ
        (zIndependentCoefficient B) (identityDrift d) S K →
      ∀ (σ τ : ℝ) (hστ : σ < τ), ∀ v ξ z : Vec d,
        ((fourierProjection K (wholeSpaceQuery σ τ hστ.le v z) ξ).variation
          univ).toReal ≤ C * exp (-c * (τ - σ) *
            vecEuclideanNorm ξ ^ (2 / 3 : ℝ)) := by
  have hEvol := exists_terminalEvolution_of_classical hLE hH
  obtain ⟨C, c, hC, hc, hdecay⟩ := fourier_decay_whole_space_of_unitBlock
    d hd lam Lam hlam hLam hEvol (unit_frequency_block_W hEvol d hd lam Lam hlam hLam)
  refine ⟨C, c, hC, hc, ?_⟩
  intro B hB S K hreal σ τ hστ v ξ z
  have hcov := (iteration_evolution_clauses hEvol hd hlam hLam B hB S K hreal).2.2
  rw [fourierKernel_eq_startingPosition K hcov]
  exact hdecay B hB S K hreal σ τ hστ v ξ (wholeSpaceQuery σ τ hστ.le v 0)
    rfl _ (fourierKernel_spec K σ τ hστ.le ξ v)

/-- A full-space evolution dominates the same canonical ball kernel, by the proved
source domain-monotonicity clause and uniqueness of the realizing ball pair. -/
theorem ballExit_exists_full_evolution {R : ℝ} (hR : 0 < R) :
    ∃ (S : TerminalOperatorFamily (wholeSpace d) (fun _ => 0))
      (K : MovingFiberKernel (wholeSpace d) (fun _ => 0)),
      RealizesTerminalEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ
        (zIndependentCoefficient B) (identityDrift d) S K ∧
      ∀ q : EvolutionQuery (euclideanBall v₀ R) (fun _ => 0),
        (localBallKernel hH hLE hd hlam hLam B hB v₀ hR).master q ≤
          K.master (wholeSpaceQuery q.1.1 q.1.2.1 q.2.1 q.1.2.2.1 q.1.2.2.2) := by
  obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  have hb := identityDrift_bounds d
  obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, hmono, -⟩ :=
    exists_terminalEvolution_of_classical hLE hH d hd lam Lam 1 1 hlam hLam
      one_pos le_rfl (wholeSpace d) (fun _ => 0)
      (zIndependentCoefficient B) (identityDrift d) (wholeSpace_admissible d)
      (zeroCurve_piecewiseC1 d) hBs hBsym hBell (identityDrift_smooth d) hb.1 hb.2
  have hreal : RealizesTerminalEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ
      (zIndependentCoefficient B) (identityDrift d) S K := ⟨hc, hi, he, hcomp⟩
  refine ⟨S, K, hreal, ?_⟩
  have hsub : ∀ σ, movingDomain (euclideanBall v₀ R) (fun _ => 0) σ ⊆
      movingDomain (wholeSpace d) (fun _ => 0) σ := by
    intro σ
    simp only [movingDomain, translateSet_zero]
    exact subset_univ _
  have hdom := domainMonotone_of_realizes (zIndependentCoefficient B) (identityDrift d)
    K hmono (euclideanBall v₀ R) (fun _ => 0) (localBall_admissible v₀ hR)
    (zeroCurve_piecewiseC1 d) hsub (localBallEvolution hH hLE hd hlam hLam B hB v₀ hR).1
    (localBallKernel hH hLE hd hlam hLam B hB v₀ hR)
    (localBallEvolution_realizes hH hLE hd hlam hLam B hB v₀ hR)
  intro q
  exact hdom q
end

section
open HypoellipticAleksandrov
/-- The killed Fourier estimate, relative only to the two analytic hypotheses (Hörmander and
Lieberman) and with the literal valid query of the canonical ball kernel. -/
theorem ballKernel_short_time_fourier
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
        (v₀ : Vec d) (R : ℝ) (hR : 0 < R)
        (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}),
      P.1.velocity ∈ euclideanBall v₀ (3 * R / 4) →
      T.1 - P.1.time ≤ R ^ 2 / 8 →
      let Kb := localBallKernel hH hLE hd hlam hLam B hB v₀ hR
      ∀ (ξ : Vec d)
        (q : EvolutionQuery (euclideanBall v₀ R) (fun _ => 0)),
        q.1 = (P.1.time, (T.1, (P.1.velocity, P.1.position))) →
        ((fourierProjection Kb q ξ).variation univ).toReal ≤
          C * (exp (-c * R ^ 2 / (T.1 - P.1.time)) +
            exp (-c * (T.1 - P.1.time) *
              vecEuclideanNorm ξ ^ (2 / 3 : ℝ))) := by
  obtain ⟨Cs, cs, hCs, hcs, hloss⟩ :=
    ballKernel_short_time_loss hH hLE d hd lam Lam hlam hLam
  obtain ⟨Cf, cf, hCf, hcf, hdecay⟩ :=
    ballExit_full_fourier_decay hH hLE d hd lam Lam hlam hLam
  refine ⟨max Cs Cf, min cs cf, hCs.trans_le (le_max_left _ _), lt_min hcs hcf, ?_⟩
  intro B hB v₀ R hR P T hv hsmall
  dsimp only
  intro ξ q hq
  have hq0 : q = ballEvolutionQuery P T := Subtype.ext hq
  rw [hq0]
  obtain ⟨Sf, Kf, hreal, hdom⟩ :=
    ballExit_exists_full_evolution hH hLE hd hlam hLam B hB v₀ hR
  let Kb := localBallKernel hH hLE hd hlam hLam B hB v₀ hR
  let qf := wholeSpaceQuery P.1.time T.1 T.2.le P.1.velocity P.1.position
  have hdef := killedFourier_variation_le_full_add_loss Kb Kf (ballEvolutionQuery P T)
    qf rfl (hdom (ballEvolutionQuery P T)) ξ
  have hf := hdecay B hB Sf Kf hreal P.1.time T.1 T.2
    P.1.velocity ξ P.1.position
  have hs := hloss B hB v₀ R hR P T hv hsmall
  let x := R ^ 2 / (T.1 - P.1.time)
  let y := (T.1 - P.1.time) * vecEuclideanNorm ξ ^ (2 / 3 : ℝ)
  have hx : 0 ≤ x := div_nonneg (sq_nonneg R) (sub_pos.mpr T.2).le
  have hy : 0 ≤ y := mul_nonneg (sub_pos.mpr T.2).le
    (rpow_nonneg (vecEuclideanNorm_nonneg ξ) _)
  have hs' : 1 - (Kb.master (ballEvolutionQuery P T)).real univ ≤
      Cs * exp (-cs * x) := by
    change 1 - (Kb.master (ballEvolutionQuery P T)).real univ ≤
      Cs * exp (-cs * R ^ 2 / (T.1 - P.1.time)) at hs
    have he : -cs * R ^ 2 / (T.1 - P.1.time) = -cs * x := by
      ring
    rwa [he] at hs
  have hf' : ((fourierProjection Kf qf ξ).variation univ).toReal ≤
      Cf * exp (-cf * y) := by
    convert hf using 1
    congr 2
    ring
  calc
    _ ≤ ((fourierProjection Kf qf ξ).variation univ).toReal +
        (1 - (Kb.master (ballEvolutionQuery P T)).real univ) := by
      linarith only [hdef]
    _ ≤ Cs * exp (-cs * x) + Cf * exp (-cf * y) :=
      (add_le_add hf' hs').trans_eq (add_comm _ _)
    _ ≤ max Cs Cf * (exp (-min cs cf * x) + exp (-min cs cf * y)) :=
      ballExit_combine_exponentials hCs.le hCf.le hx hy
    _ = _ := by
      congr 2 <;> congr 1 <;> dsimp only [x, y] <;> ring
end

section
open scoped ENNReal
section
variable {d : ℕ}

/-- The literal exit Fourier measure has the density-map integral characterization. -/
theorem exitFourier_apply
    (ω : Measure (Vec d × TimeVelocity d)) [IsFiniteMeasure ω]
    (ξ : Vec d) (E : Set (TimeVelocity d)) (hE : MeasurableSet E) :
    exitFourier ω ξ E = ∫ z in Prod.snd ⁻¹' E, exitPhase ξ z ∂ω := by
  unfold exitFourier
  rw [VectorMeasure.map_apply _ measurable_snd hE,
    withDensityᵥ_apply (integrable_exitPhase ω ξ) (measurable_snd hE)]

/-- Fourier density and projection cannot increase the total mass of a finite exit measure. -/
theorem exitFourier_variation_le
    (ω : Measure (Vec d × TimeVelocity d)) [IsFiniteMeasure ω] (ξ : Vec d) :
    (exitFourier ω ξ).variation ≤ ω.map Prod.snd := by
  apply VectorMeasure.variation_map_le.trans
  rw [Measure.variation_withDensityᵥ (integrable_exitPhase ω ξ)]
  have hp : (fun z => ‖exitPhase ξ z‖ₑ) = 1 := by
    funext z
    rw [← ofReal_norm, norm_exitPhase]
    norm_num
  rw [hp, withDensity_one]

/-- The Fourier total variation is bounded by the original finite total mass. -/
theorem exitFourier_totalVariation_le_mass
    (ω : Measure (Vec d × TimeVelocity d)) [IsFiniteMeasure ω] (ξ : Vec d) :
    (exitFourier ω ξ).variation univ ≤ ω univ := by
  have h := Measure.le_iff.mp (exitFourier_variation_le ω ξ) univ MeasurableSet.univ
  rwa [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ] at h

end

/-- The actual ball exit Fourier measure has total variation at most one. -/
theorem ballExit_fourier_totalVariation_le_one {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}) (ξ : Vec d) :
    (exitFourier (ballExit hH hLE hd hlam hLam B hB v₀ hR P T) ξ).variation univ ≤ 1 := by
  exact (exitFourier_totalVariation_le_mass _ ξ).trans_eq
    (ballExit_mass hH hLE hd hlam hLam B hB v₀ hR P T)
end

section
open ProbabilityTheory
section
variable {d : ℕ} (P : KineticPoint d)
include P

/-- The literal physical test for a Fourier measure on an exit-data set. -/
def exitFourierTest (v₀ ξ : Vec d)
    (E : Set (TimeVelocity d)) (Q : KineticPoint d) : ℂ :=
  {Q : KineticPoint d | (Q.time, Q.velocity) ∈ E}.indicator
    (exitPhase ξ ∘ exitCoordinates P v₀) Q

/-- Fourier tests are measurable for each Borel exit-data set. -/
theorem measurable_exitFourierTest (v₀ ξ : Vec d)
    {E : Set (TimeVelocity d)} (hE : MeasurableSet E) :
    Measurable (exitFourierTest P v₀ ξ E) :=
  ((continuous_exitPhase ξ).comp (continuous_exitCoordinates P v₀)).measurable.indicator
    (hE.preimage (continuous_time.prodMk continuous_velocity).measurable)

/-- Every physical Fourier test has modulus at most one. -/
theorem norm_exitFourierTest_le_one (v₀ ξ : Vec d)
    (E : Set (TimeVelocity d)) (Q : KineticPoint d) :
    ‖exitFourierTest P v₀ ξ E Q‖ ≤ 1 := by
  unfold exitFourierTest
  by_cases hQ : (Q.time, Q.velocity) ∈ E
  · rw [indicator_of_mem (show Q ∈ {Q | (Q.time, Q.velocity) ∈ E} from hQ)]
    exact (norm_exitPhase ξ _).le
  · rw [indicator_of_notMem (show Q ∉ {Q | (Q.time, Q.velocity) ∈ E} from hQ)]
    simp

end

/-- The centered Fourier measure of any finite physical measure has the raw test formula. -/
theorem exitFourier_map_exitCoordinates_apply {d : ℕ}
    (μ : Measure (KineticPoint d)) [IsFiniteMeasure μ]
    (P : KineticPoint d) (v₀ ξ : Vec d)
    (E : Set (TimeVelocity d)) (hE : MeasurableSet E) :
    exitFourier (μ.map (exitCoordinates P v₀)) ξ E =
      ∫ Q, exitFourierTest P v₀ ξ E Q ∂μ := by
  rw [exitFourier_apply _ ξ E hE, ← integral_indicator (hE.preimage measurable_snd)]
  have hg :=
    (continuous_exitPhase ξ).measurable.indicator (hE.preimage measurable_snd)
  rw [integral_map (continuous_exitCoordinates P v₀).measurable.aemeasurable
    hg.aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall (fun Q => by
    by_cases hQ : (Q.time, Q.velocity) ∈ E <;>
      simp [exitFourierTest, exitCoordinates, hQ])

/-- Bochner Fubini holds for bounded complex Fourier tests in the genuine later mixture. -/
theorem ballExitRestart_integral_complex {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (H : {t : ℝ // P.1.time < t ∧ t < T.1})
    (g : KineticPoint d → ℂ) (hg : Measurable g)
    (hgb : ∃ M : ℝ, ∀ Q, ‖g Q‖ ≤ M) :
    (∫ Q, g Q ∂ballExitRestart hH hLE hd hlam hLam B hB v₀ hR P T H) =
      ∫ w, (∫ Q, g Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR
        (ballStateStart H.1 w) ⟨T.1, H.2.2⟩)
        ∂(localBallKernel hH hLE hd hlam hLam B hB v₀ hR).fiberKernel
          (isOpen_euclideanBall v₀ R).measurableSet P.1.time H.1 H.2.1.le
          (ballStartState P) := by
  have hf := ballExit_fiber_isFinite hH hLE hd hlam hLam B hB v₀ hR P ⟨H.1, H.2.1⟩
  let κ := (localBallKernel hH hLE hd hlam hLam B hB v₀ hR).fiberKernel
    (isOpen_euclideanBall v₀ R).measurableSet P.1.time H.1 H.2.1.le (ballStartState P)
  let K := ballBoundaryKernel hH hLE hd hlam hLam B hB v₀ hR H.1 T.1 H.2.2
  have heq : (K ∘ₖ Kernel.const Unit κ) () =
      ballExitRestart hH hLE hd hlam hLam B hB v₀ hR P T H := by
    rw [Kernel.comp_apply, Kernel.const_apply]
    rfl
  obtain ⟨M, hM⟩ := hgb
  have hi : Integrable g (ballExitRestart hH hLE hd hlam hLam B hB v₀ hR P T H) :=
    Integrable.of_bound hg.aestronglyMeasurable M (Eventually.of_forall hM)
  have h := Kernel.integral_comp (heq.symm ▸ hi)
  rw [heq] at h
  exact h
end

section
open ProbabilityTheory
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- The actual later Fourier exit measure, defined only on valid velocities. -/
def ballLaterExitFourier (s T : ℝ) (hsT : s < T) (ξ : Vec d)
    (v : EvolutionPosition (euclideanBall v₀ R) (fun _ => 0) s) :
    ComplexMeasure (TimeVelocity d) :=
  exitFourier (ballExit hH hLE hd hlam hLam B hB v₀ hR
    (ballStateStart s (positionStateZero _ _ s v)) ⟨T, hsT⟩) ξ

/-- Each Borel test of the later Fourier family is measurably parameterized by valid velocity. -/
theorem measurable_ballLaterExitFourier_apply (s T : ℝ) (hsT : s < T) (ξ : Vec d)
    (E : Set (TimeVelocity d)) (hE : MeasurableSet E) :
    Measurable (fun v => ballLaterExitFourier hH hLE hd hlam hLam B hB v₀ hR
      s T hsT ξ v E) := by
  let P : KineticPoint d := ⟨s, 0, 0⟩
  let K := ballBoundaryKernel hH hLE hd hlam hLam B hB v₀ hR s T hsT
  have hm := ((measurable_exitFourierTest P v₀ ξ hE).stronglyMeasurable.integral_kernel
    (κ := K)).measurable.comp (measurable_positionStateZero (euclideanBall v₀ R)
      (fun _ => 0) s)
  convert hm using 1
  funext v
  exact exitFourier_map_exitCoordinates_apply _ P v₀ ξ E hE

/-- The later actual Fourier exit measure has variation at most one for every valid velocity. -/
theorem ballLaterExitFourier_variation_le_one (s T : ℝ) (hsT : s < T) (ξ : Vec d)
    (v : EvolutionPosition (euclideanBall v₀ R) (fun _ => 0) s) :
    (ballLaterExitFourier hH hLE hd hlam hLam B hB v₀ hR s T hsT ξ v).variation univ ≤ 1 :=
  ballExit_fourier_totalVariation_le_one hH hLE hd hlam hLam B hB v₀ hR _ _ ξ

/-- Extending only scalar tests by zero gives a measurable ambient-velocity integrand.
The later exit measures themselves retain their valid-velocity carrier. -/
def ballLaterExitFourierTest (s T : ℝ) (hsT : s < T) (ξ : Vec d)
    (E : Set (TimeVelocity d)) : Vec d → ℂ :=
  Function.extend Subtype.val
    (fun v => ballLaterExitFourier hH hLE hd hlam hLam B hB v₀ hR s T hsT ξ v E)
    (fun _ => 0)

/-- The extended scalar Fourier test remains measurable. -/
theorem measurable_ballLaterExitFourierTest (s T : ℝ) (hsT : s < T) (ξ : Vec d)
    (E : Set (TimeVelocity d)) (hE : MeasurableSet E) :
    Measurable (ballLaterExitFourierTest hH hLE hd hlam hLam B hB v₀ hR s T hsT ξ E) :=
  (MeasurableEmbedding.subtype_coe
    (measurableSet_movingDomain (isOpen_euclideanBall v₀ R).measurableSet s)).measurable_extend
      (measurable_ballLaterExitFourier_apply hH hLE hd hlam hLam B hB v₀ hR
        s T hsT ξ E hE) measurable_const

/-- On valid velocities the extended scalar test is the actual later measure evaluation. -/
theorem ballLaterExitFourierTest_valid (s T : ℝ) (hsT : s < T) (ξ : Vec d)
    (E : Set (TimeVelocity d))
    (v : EvolutionPosition (euclideanBall v₀ R) (fun _ => 0) s) :
    ballLaterExitFourierTest hH hLE hd hlam hLam B hB v₀ hR s T hsT ξ E v.1 =
      ballLaterExitFourier hH hLE hd hlam hLam B hB v₀ hR s T hsT ξ v E :=
  Subtype.val_injective.extend_apply _ _ _

/-- The ambient scalar extension is zero away from the genuine valid-velocity fiber. -/
theorem ballLaterExitFourierTest_invalid (s T : ℝ) (hsT : s < T) (ξ : Vec d)
    (E : Set (TimeVelocity d)) (v : Vec d)
    (hv : v ∉ movingDomain (euclideanBall v₀ R) (fun _ => 0) s) :
    ballLaterExitFourierTest hH hLE hd hlam hLam B hB v₀ hR s T hsT ξ E v = 0 := by
  apply Function.extend_apply'
  rintro ⟨w, hw⟩
  exact hv (hw ▸ w.2)
end

section
section
variable {d : ℕ} (P : KineticPoint d) (s : ℝ)
include P s

/-- Centering the first time step multiplies its displacement Fourier transform by this phase. -/
def exitFourierStepPhase (v₀ ξ : Vec d) : ℂ :=
  Complex.exp (Complex.I * (vecDot ξ ((s - P.time) • v₀) : ℂ))

/-- The centering step is a phase of modulus one. -/
theorem norm_exitFourierStepPhase (v₀ ξ : Vec d) :
    ‖exitFourierStepPhase P s v₀ ξ‖ = 1 := by
  simp [exitFourierStepPhase, Complex.norm_exp, Complex.mul_re]

end

/-- Physical centered Fourier tests factor at the true intermediate physical pole. -/
theorem exitFourierTest_factor {d : ℕ} (P W Q : KineticPoint d)
    (v₀ ξ : Vec d) (E : Set (TimeVelocity d)) :
    exitFourierTest P v₀ ξ E Q =
      exitFourierStepPhase P W.time v₀ ξ *
        fourierPhase ξ P.position (W.velocity, W.position) * exitFourierTest W v₀ ξ E Q := by
  have hd : vecDot ξ (Q.position - P.position - (Q.time - P.time) • v₀) =
      -vecDot ξ ((W.time - P.time) • v₀) +
        (vecDot ξ (W.position - P.position) +
          vecDot ξ (Q.position - W.position - (Q.time - W.time) • v₀)) := by
    unfold vecDot
    rw [← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp
    ring
  have hex : -Complex.I *
      (vecDot ξ (Q.position - P.position - (Q.time - P.time) • v₀) : ℂ) =
      Complex.I * (vecDot ξ ((W.time - P.time) • v₀) : ℂ) +
        (-Complex.I * (vecDot ξ (W.position - P.position) : ℂ) +
          -Complex.I *
            (vecDot ξ (Q.position - W.position - (Q.time - W.time) • v₀) : ℂ)) := by
    rw [hd]
    push_cast
    ring
  by_cases hQ : (Q.time, Q.velocity) ∈ E
  · simp only [exitFourierTest,
      indicator_of_mem (show Q ∈ {Q | (Q.time, Q.velocity) ∈ E} from hQ),
      Function.comp_apply, exitPhase, exitCoordinates, exitFourierStepPhase, fourierPhase]
    rw [hex, Complex.exp_add, Complex.exp_add, mul_assoc]
  · simp only [exitFourierTest,
      indicator_of_notMem (show Q ∉ {Q | (Q.time, Q.velocity) ∈ E} from hQ), mul_zero]

variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- Position covariance identifies later poles with the zero-position Fourier family. -/
theorem ballLaterExitFourier_eq_state (s T : ℝ) (hsT : s < T) (ξ : Vec d)
    (w : EvolutionState (euclideanBall v₀ R) (fun _ => 0) s) :
    ballLaterExitFourier hH hLE hd hlam hLam B hB v₀ hR s T hsT ξ
      ⟨w.1.1, w.2.1⟩ =
      exitFourier (ballExit hH hLE hd hlam hLam B hB v₀ hR
        (ballStateStart s w) ⟨T, hsT⟩) ξ := by
  let v : EvolutionPosition (euclideanBall v₀ R) (fun _ => 0) s := ⟨w.1.1, w.2.1⟩
  let P := ballStateStart s (positionStateZero _ _ s v)
  have h := ballExit_translation hH hLE hd hlam hLam B hB v₀ hR w.1.2 P ⟨T, hsT⟩
  let F (x : Vec d) := exitFourier (ballExit hH hLE hd hlam hLam B hB v₀ hR
    ⟨⟨s, x, w.1.1⟩, ball_state_velocity_mem s w⟩ ⟨T, hsT⟩) ξ
  have hh := congrArg (fun μ => exitFourier μ ξ) h.symm
  exact hh.trans (congrArg F (zero_add w.1.2))

/-- The zero-extended scalar test has modulus at most one on every ambient velocity. -/
theorem norm_ballLaterExitFourierTest_le_one (s T : ℝ) (hsT : s < T) (ξ : Vec d)
    (E : Set (TimeVelocity d)) (v : Vec d) :
    ‖ballLaterExitFourierTest hH hLE hd hlam hLam B hB v₀ hR s T hsT ξ E v‖ ≤ 1 := by
  by_cases hv : v ∈ movingDomain (euclideanBall v₀ R) (fun _ => 0) s
  · rw [ballLaterExitFourierTest_valid hH hLE hd hlam hLam B hB v₀ hR
      s T hsT ξ E ⟨v, hv⟩]
    let ν := ballLaterExitFourier hH hLE hd hlam hLam B hB v₀ hR s T hsT ξ ⟨v, hv⟩
    have he := (measure_mono (subset_univ E)).trans
      (ballLaterExitFourier_variation_le_one hH hLE hd hlam hLam B hB v₀ hR
        s T hsT ξ ⟨v, hv⟩)
    exact (VectorMeasure.norm_measure_le_variation
      (μ := ν) (ne_of_lt (he.trans_lt one_lt_top))).trans
      (by simpa only [Measure.real, toReal_one] using
        toReal_mono one_ne_top he)
  · rw [ballLaterExitFourierTest_invalid hH hLE hd hlam hLam B hB v₀ hR s T hsT ξ E v hv]
    simp
end

section
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- The genuine restart Fourier measure is the killed Fourier projection composed with
actual later exits, with the exact unit centering phase. -/
theorem ballExitRestart_fourier_apply
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (H : {t : ℝ // P.1.time < t ∧ t < T.1}) (ξ : Vec d)
    (E : Set (TimeVelocity d)) (hE : MeasurableSet E) :
    exitFourier ((ballExitRestart hH hLE hd hlam hLam B hB v₀ hR P T H).map
      (exitCoordinates P.1 v₀)) ξ E =
      exitFourierStepPhase P.1 H.1 v₀ ξ *
        ∫ᵛ v, ballLaterExitFourierTest hH hLE hd hlam hLam B hB v₀ hR
          H.1 T.1 H.2.2 ξ E v
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            fourierProjection (localBallKernel hH hLE hd hlam hLam B hB v₀ hR)
              (ballEvolutionQuery P ⟨H.1, H.2.1⟩) ξ] := by
  let K := localBallKernel hH hLE hd hlam hLam B hB v₀ hR
  let q := ballEvolutionQuery P ⟨H.1, H.2.1⟩
  let f := ballLaterExitFourierTest hH hLE hd hlam hLam B hB v₀ hR H.1 T.1 H.2.2 ξ E
  have hfm := measurable_ballLaterExitFourierTest hH hLE hd hlam hLam B hB v₀ hR
    H.1 T.1 H.2.2 ξ E hE
  have hfb : ∃ C : ℝ, ∀ v, ‖f v‖ ≤ C := ⟨1, fun v =>
    norm_ballLaterExitFourierTest_le_one hH hLE hd hlam hLam B hB v₀ hR
      H.1 T.1 H.2.2 ξ E v⟩
  rw [exitFourier_map_exitCoordinates_apply _ P.1 v₀ ξ E hE,
    ballExitRestart_integral_complex hH hLE hd hlam hLam B hB v₀ hR P T H
      (exitFourierTest P.1 v₀ ξ E) (measurable_exitFourierTest _ _ _ hE)
      ⟨1, norm_exitFourierTest_le_one _ _ _ _⟩,
    fourierProjection_integral_complex K q ξ _ (fourierProjection_spec K q ξ) f hfm hfb]
  change _ = exitFourierStepPhase P.1 H.1 v₀ ξ *
    ∫ w, f w.1 * fourierPhase ξ P.1.position w
      ∂K.master (evolutionQueryOfState (euclideanBall v₀ R) (fun _ => 0)
        P.1.time H.1 H.2.1.le (ballStartState P))
  rw [master_integral_eq_fiber K (isOpen_euclideanBall v₀ R).measurableSet
    P.1.time H.1 H.2.1.le (ballStartState P)
    (fun w => f w.1 * fourierPhase ξ P.1.position w)
    ((hfm.comp measurable_fst).mul (continuous_fourierPhase ξ _).measurable),
    ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  let W := (ballStateStart H.1 w).1
  have heq :=
    funext (fun Q => exitFourierTest_factor P.1 W Q v₀ ξ E)
  rw [heq]
  dsimp only
  rw [integral_const_mul]
  change exitFourierStepPhase P.1 H.1 v₀ ξ * fourierPhase ξ P.1.position w.1 *
      (∫ Q, exitFourierTest W v₀ ξ E Q
        ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR (ballStateStart H.1 w) ⟨T.1, H.2.2⟩) = _
  rw [← exitFourier_map_exitCoordinates_apply _ W v₀ ξ E hE]
  have hfvalid := ballLaterExitFourierTest_valid hH hLE hd hlam hLam B hB v₀ hR
    H.1 T.1 H.2.2 ξ E ⟨w.1.1, w.2.1⟩
  rw [ballLaterExitFourier_eq_state hH hLE hd hlam hLam B hB v₀ hR
    H.1 T.1 H.2.2 ξ w] at hfvalid
  change _ = exitFourierStepPhase P.1 H.1 v₀ ξ * (f w.1.1 * fourierPhase ξ P.1.position w.1)
  dsimp only [f]
  rw [hfvalid]
  dsimp only [ballExit, W]
  ring
end

section
open scoped ENNReal
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- Composing with actual later exits contracts the killed Fourier total variation. -/
theorem ballExitRestart_fourier_variation_le
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (H : {t : ℝ // P.1.time < t ∧ t < T.1}) (ξ : Vec d) :
    (exitFourier ((ballExitRestart hH hLE hd hlam hLam B hB v₀ hR P T H).map
      (exitCoordinates P.1 v₀)) ξ).variation univ ≤
      (fourierProjection (localBallKernel hH hLE hd hlam hLam B hB v₀ hR)
        (ballEvolutionQuery P ⟨H.1, H.2.1⟩) ξ).variation univ := by
  let ν := fourierProjection (localBallKernel hH hLE hd hlam hLam B hB v₀ hR)
    (ballEvolutionQuery P ⟨H.1, H.2.1⟩) ξ
  let η := exitFourier ((ballExitRestart hH hLE hd hlam hLam B hB v₀ hR P T H).map
    (exitCoordinates P.1 v₀)) ξ
  let f (E : Set (TimeVelocity d)) :=
    ballLaterExitFourierTest hH hLE hd hlam hLam B hB v₀ hR H.1 T.1 H.2.2 ξ E
  have hmulNorm : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ofReal_le_ofReal
      (LinearMap.mkContinuous₂_norm_le (LinearMap.mul ℝ ℂ) zero_le_one
        (fun x y => by simpa only [LinearMap.mul_apply', one_mul] using norm_mul_le x y))).trans_eq
      ofReal_one
  by_contra hn
  have hlt := lt_of_not_ge hn
  obtain ⟨partition, _, hpartitiond, hpartitionm, hpartitiongt⟩ :=
    VectorMeasure.exists_lt_sum_of_lt_variation η MeasurableSet.univ hlt
  have hsum : ∑ E ∈ partition, ‖η E‖ₑ ≤ ν.variation univ := by
    calc
      _ ≤ ∑ E ∈ partition, ∫⁻ v, ‖f E v‖ₑ ∂ν.variation := by
        apply sum_le_sum
        intro E hE
        dsimp only [η]
        rw [ballExitRestart_fourier_apply hH hLE hd hlam hLam B hB v₀ hR P T H ξ E
          (hpartitionm E hE), enorm_mul, ← ofReal_norm, norm_exitFourierStepPhase,
          ofReal_one, one_mul]
        exact VectorMeasure.enorm_integral_le_lintegral_enorm |>.trans
          (by simpa only [one_mul] using
            (mul_le_mul' hmulNorm (le_refl (∫⁻ v, ‖f E v‖ₑ ∂ν.variation))))
      _ = ∫⁻ v, ∑ E ∈ partition, ‖f E v‖ₑ ∂ν.variation := by
        rw [lintegral_finsetSum partition (fun E hE =>
          (measurable_ballLaterExitFourierTest hH hLE hd hlam hLam B hB v₀ hR
            H.1 T.1 H.2.2 ξ E (hpartitionm E hE)).enorm)]
      _ ≤ ∫⁻ _v, (1 : ℝ≥0∞) ∂ν.variation := by
        apply lintegral_mono
        intro v
        dsimp only
        by_cases hv : v ∈ movingDomain (euclideanBall v₀ R) (fun _ => 0) H.1
        · have heq : (∑ E ∈ partition, ‖f E v‖ₑ) =
              ∑ E ∈ partition, ‖ballLaterExitFourier hH hLE hd hlam hLam B hB v₀ hR
                H.1 T.1 H.2.2 ξ ⟨v, hv⟩ E‖ₑ := by
            apply sum_congr rfl
            intro E _
            dsimp only [f]
            rw [ballLaterExitFourierTest_valid hH hLE hd hlam hLam B hB v₀ hR
              H.1 T.1 H.2.2 ξ E ⟨v, hv⟩]
          rw [heq]
          exact (VectorMeasure.le_variation _ MeasurableSet.univ
            (fun E _ => subset_univ E) hpartitiond).trans
            (ballLaterExitFourier_variation_le_one hH hLE hd hlam hLam B hB v₀ hR
              H.1 T.1 H.2.2 ξ ⟨v, hv⟩)
        · have heq : (∑ E ∈ partition, ‖f E v‖ₑ) = 0 := by
            apply sum_eq_zero
            intro E _
            dsimp only [f]
            rw [ballLaterExitFourierTest_invalid hH hLE hd hlam hLam B hB v₀ hR
              H.1 T.1 H.2.2 ξ E v hv, enorm_zero]
          rw [heq]
          exact zero_le
      _ = ν.variation univ := by simp only [lintegral_const, one_mul]
  exact (not_lt_of_ge hsum) hpartitiongt
end

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
