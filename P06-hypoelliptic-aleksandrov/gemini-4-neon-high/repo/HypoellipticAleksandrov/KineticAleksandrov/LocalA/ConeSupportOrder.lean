module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundaryFunctional
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.FourierKernelsVariation
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TranslationCovarianceSolution
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierBound
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Trigonometric
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.Assembly
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierSet
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE
open Set

variable {d : ℕ} (B : CoefficientField d)

section
open MeasureTheory SectionTwo Evolution Autonomous
open scoped CompactlySupported ENNReal
/-- The actual closed physical trace is locally compact. -/
instance localTrace_locallyCompactSpace {d : ℕ} (a T : ℝ) (v₀ : Vec d) (R : ℝ) :
    LocallyCompactSpace (localTrace a T v₀ R) := by
  let : LocallyCompactSpace (KineticPoint d) :=
    (KineticPoint.homeomorphProd d).isClosedEmbedding.locallyCompactSpace
  exact (isClosed_localTrace a T v₀ R).locallyCompactSpace

/-- The trace carrier has a countable topological basis. -/
instance localTrace_secondCountableTopology {d : ℕ} (a T : ℝ) (v₀ : Vec d) (R : ℝ) :
    SecondCountableTopology (localTrace a T v₀ R) := by
  let : SecondCountableTopology (KineticPoint d) :=
    (KineticPoint.homeomorphProd d).secondCountableTopology
  infer_instance

variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- The exact planned unique finite ambient measure characterized by smooth boundary values. -/
theorem existsUnique_ballExitMeasure
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}) :
    ∃! μ : Measure (KineticPoint d),
      IsFiniteMeasure μ ∧
      μ ((localTrace P.1.time T.1 v₀ R)ᶜ) = 0 ∧
      ∀ φ : KineticPoint d → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm) →
        HasCompactSupport φ →
        (∫ Q, φ Q ∂μ) =
          ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR P.1.time T.1 φ P.1 := by
  obtain ⟨ℓ, hℓ, -⟩ := existsUnique_ballBoundaryFunctional hH hLE hd hlam hLam B hB v₀ hR P T
  obtain ⟨ν, hν, -⟩ := existsUnique_boundaryFunctional_measure ℓ hℓ.1
  let : IsFiniteMeasure ν := ⟨hν.1.trans_lt (by simp)⟩
  let μ := ν.map (Subtype.val : localTrace P.1.time T.1 v₀ R → KineticPoint d)
  have hμ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hsupport : μ (localTrace P.1.time T.1 v₀ R)ᶜ = 0 := by
    dsimp only [μ]
    rw [Measure.map_apply measurable_subtype_coe
      (measurableSet_localTrace P.1.time T.1 v₀ R).compl]
    have heq : (Subtype.val : localTrace P.1.time T.1 v₀ R → KineticPoint d) ⁻¹'
        (localTrace P.1.time T.1 v₀ R)ᶜ = ∅ := by
      ext Q
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
      exact not_not.mpr Q.2
    rw [heq, measure_empty]
  have htests : ∀ φ : KineticPoint d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm) →
      HasCompactSupport φ → (∫ Q, φ Q ∂μ) =
        ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR P.1.time T.1 φ P.1 := by
    intro φ hφ hc
    let f : boundaryProbeSubmodule d := ⟨φ ∘ (KineticPoint.equivProd d).symm,
      hφ, hc.comp_homeomorph (KineticPoint.homeomorphProd d).symm⟩
    have heq : boundaryProbePhysical f = φ := by
      funext Q
      exact congrArg φ ((KineticPoint.equivProd d).symm_apply_apply Q)
    dsimp only [μ]
    rw [integral_map measurable_subtype_coe.aemeasurable
      (boundary_probe_continuous φ hφ).measurable.aestronglyMeasurable]
    have h := (hν.2 (boundaryProbeCcLinear P.1.time T.1 v₀ R f)).trans (hℓ.2 f)
    change (∫ Q, boundaryProbePhysical f Q.1 ∂ν) =
      ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR P.1.time T.1
        (boundaryProbePhysical f) P.1 at h
    rw [heq] at h
    exact h
  refine ⟨μ, ⟨hμ, hsupport, htests⟩, ?_⟩
  intro μ' hμ'
  let : IsFiniteMeasure μ' := hμ'.1
  exact boundary_measure_ext μ' μ (fun φ hφ hc =>
    (hμ'.2.2 φ hφ hc).trans (htests φ hφ hc).symm)
end

section
open MeasureTheory
open scoped ENNReal
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : SectionTwo.IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

section
variable (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})

/-- The actual finite exit measure, chosen only after full existence and uniqueness. -/
def ballExitRaw :
    Measure (KineticPoint d) :=
  (existsUnique_ballExitMeasure hH hLE hd hlam hLam B hB v₀ hR P T).exists.choose

/-- Full finite-measure, trace-support and smooth-test characterization of the choice. -/
theorem ballExitRaw_spec :
    IsFiniteMeasure (ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T) ∧
    ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T (localTrace P.1.time T.1 v₀ R)ᶜ = 0 ∧
    ∀ φ : KineticPoint d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm) →
      HasCompactSupport φ →
      (∫ Q, φ Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T) =
        ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR P.1.time T.1 φ P.1 :=
  (existsUnique_ballExitMeasure hH hLE hd hlam hLam B hB v₀ hR P T).exists.choose_spec

end

/-- The chosen exit measure is finite. -/
instance ballExitRaw_isFiniteMeasure (P : LocalBallStart v₀ R)
    (T : {t : ℝ // P.1.time < t}) :
    IsFiniteMeasure (ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T) :=
  (ballExitRaw_spec hH hLE hd hlam hLam B hB v₀ hR P T).1

section
variable (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})

/-- The stated smooth-test identity alone determines the selected finite ambient measure. -/
theorem ballExitRaw_unique
    (μ : Measure (KineticPoint d)) [IsFiniteMeasure μ]
    (hμ : ∀ φ : KineticPoint d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm) →
      HasCompactSupport φ → (∫ Q, φ Q ∂μ) =
        ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR P.1.time T.1 φ P.1) :
    μ = ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T := by
  apply boundary_measure_ext
  intro φ hφ hc
  exact (hμ φ hφ hc).trans ((ballExitRaw_spec hH hLE hd hlam hLam B hB v₀ hR P T).2.2
    φ hφ hc).symm

/-- Exit coordinates retain absolute exit time and exit velocity, and subtract free transport. -/
def ballExit :
    Measure (Vec d × Parabolic.TimeVelocity d) :=
  Measure.map (exitCoordinates P.1 v₀) (ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T)

end

/-- The actual exit-coordinate measure is finite. -/
instance ballExit_isFiniteMeasure (P : LocalBallStart v₀ R)
    (T : {t : ℝ // P.1.time < t}) :
    IsFiniteMeasure (ballExit hH hLE hd hlam hLam B hB v₀ hR P T) := by
  unfold ballExit
  infer_instance

omit hH hLE hd hlam hLam B hB v₀ hR in
/-- The generic exit Fourier measure is the literal phase-density map to time and velocity. -/
def exitFourier (ω : Measure (Vec d × Parabolic.TimeVelocity d)) (ξ : Vec d) :
    ComplexMeasure (Parabolic.TimeVelocity d) :=
  (ω.withDensityᵥ (exitPhase ξ)).map Prod.snd

omit hH hLE hd hlam hLam B hB v₀ hR in
/-- The literal exit phase has modulus one. -/
theorem norm_exitPhase (ξ : Vec d) (Q : Vec d × Parabolic.TimeVelocity d) :
    ‖exitPhase ξ Q‖ = 1 := by
  simp [exitPhase, Complex.norm_exp, Complex.mul_re]

omit hH hLE hd hlam hLam B hB v₀ hR in
/-- The literal exit phase is continuous. -/
theorem continuous_exitPhase (ξ : Vec d) : Continuous (exitPhase ξ) := by
  unfold exitPhase vecDot
  fun_prop

omit hH hLE hd hlam hLam B hB v₀ hR in
/-- Every finite exit-coordinate measure admits the actual phase integral. -/
theorem integrable_exitPhase (ω : Measure (Vec d × Parabolic.TimeVelocity d))
    [IsFiniteMeasure ω] (ξ : Vec d) : Integrable (exitPhase ξ) ω :=
  Integrable.mono' (integrable_const (1 : ℝ))
    (continuous_exitPhase ξ).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun Q => (norm_exitPhase ξ Q).le))
end

section
open MeasureTheory SectionTwo Evolution TheoremA Parabolic
section
variable {d : ℕ} (h : Vec d)

/-- Physical position translation, preserving time and velocity. -/
def boundaryPositionShift (P : KineticPoint d) : KineticPoint d :=
  ⟨P.time, P.position + h, P.velocity⟩

/-- Physical position translation as a homeomorphism. -/
def boundaryPositionHomeomorph :
    KineticPoint d ≃ₜ KineticPoint d :=
  (KineticPoint.homeomorphProd d).trans
    (((Homeomorph.refl ℝ).prodCongr
      ((Homeomorph.addRight h).prodCongr (Homeomorph.refl (Vec d)))).trans
        (KineticPoint.homeomorphProd d).symm)

/-- Position translation preserves the prescribed smooth test class. -/
theorem boundary_shift_smooth (φ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm)) :
    ContDiff ℝ (⊤ : ℕ∞)
      ((φ ∘ boundaryPositionShift h) ∘ (KineticPoint.equivProd d).symm) :=
  hφ.comp (contDiff_fst.prodMk
    ((contDiff_snd.fst.add contDiff_const).prodMk contDiff_snd.snd))

end

/-- The physical operator commutes with position translation. -/
theorem boundary_shift_operator
    (h : Vec d) (φ : KineticPoint d → ℝ) (P : KineticPoint d) :
    forwardKineticOperator (ofTimeVelocityCoefficient B) (φ ∘ boundaryPositionShift h) P =
      forwardKineticOperator (ofTimeVelocityCoefficient B) φ (boundaryPositionShift h P) := by
  rw [forwardKineticOperator_apply, forwardKineticOperator_apply]
  have ht : kineticTimeDerivative (φ ∘ boundaryPositionShift h) P =
      kineticTimeDerivative φ (boundaryPositionShift h P) := rfl
  have hv : kineticVelocityHessian (φ ∘ boundaryPositionShift h) P =
      kineticVelocityHessian φ (boundaryPositionShift h P) := rfl
  have hx : kineticPositionGradient (φ ∘ boundaryPositionShift h) P =
      kineticPositionGradient φ (boundaryPositionShift h P) := by
    funext i
    simp only [kineticPositionGradient, classicalGradient_apply]
    exact congrArg (fun L => L (basisVec i))
      (fderiv_comp_add_right (𝕜 := ℝ)
        (f := fun x : Vec d => φ ⟨P.time, x, P.velocity⟩) (x := P.position) h)
  rw [ht, hv, hx]
  rfl

variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

/-- Canonical kernel covariance follows from existence and unique realization. -/
theorem boundary_ballKernel_covariant :
    IsTranslationCovariantEvolution (euclideanBall v₀ R) (fun _ => 0)
      (isOpen_euclideanBall v₀ R).measurableSet
      (localBallKernel hH hLE hd hlam hLam B hB v₀ hR) := by
  obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  have hb := identityDrift_bounds d
  obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, hcov, -, -⟩ :=
    exists_terminalEvolution_of_classical hLE hH d hd lam Lam 1 1 hlam hLam
      one_pos le_rfl (euclideanBall v₀ R) (fun _ => 0)
      (zIndependentCoefficient B) (identityDrift d) (localBall_admissible v₀ hR)
      (zeroCurve_piecewiseC1 d) hBs hBsym hBell (identityDrift_smooth d) hb.1 hb.2
  have hreal : RealizesTerminalEvolution (euclideanBall v₀ R) (fun _ => 0)
      (isOpen_euclideanBall v₀ R).measurableSet
      (zIndependentCoefficient B) (identityDrift d) S K := ⟨hc, hi, he, hcomp⟩
  have hK := congrArg Prod.snd
    (localBallEvolution_unique hH hLE hd hlam hLam B hB v₀ hR (S, K) hreal)
  change K = localBallKernel hH hLE hd hlam hLam B hB v₀ hR at hK
  rw [← hK]
  exact hcov (fun _ _ _ _ => rfl)

section
variable (h : Vec d)

/-- Translation of the actual absolute-time source integral. -/
theorem boundary_duhamel_translation (T : ℝ)
    (g : KineticPoint d → ℝ) (hg : Measurable g) (p : KineticPoint d) :
    duhamelPotential (localBallKernel hH hLE hd hlam hLam B hB v₀ hR) T g
      (kineticVelocityShift h p) =
    duhamelPotential (localBallKernel hH hLE hd hlam hLam B hB v₀ hR) T
      (g ∘ kineticVelocityShift h) p := by
  classical
  let K := localBallKernel hH hLE hd hlam hLam B hB v₀ hR
  unfold duhamelPotential
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  unfold duhamelIntegrand
  by_cases hp : p.time ≤ r ∧ p.position ∈
      movingDomain (euclideanBall v₀ R) (fun _ => 0) p.time
  · rw [dite_eq_left hp]
    split
    · change duhamelSourceIntegral K g
        ⟨(p.time, r, p.position, p.velocity + h), hp.1, hp.2, mem_univ _⟩ =
        duhamelSourceIntegral K (g ∘ kineticVelocityShift h)
          ⟨(p.time, r, p.position, p.velocity), hp.1, hp.2, mem_univ _⟩
      let w : EvolutionState (euclideanBall v₀ R) (fun _ => 0) p.time :=
        ⟨(p.position, p.velocity), hp.2, mem_univ _⟩
      have ht := master_translation (isOpen_euclideanBall v₀ R).measurableSet K
        (boundary_ballKernel_covariant hH hLE hd hlam hLam B hB v₀ hR)
        p.time r hp.1 w h
      change Measure.map (evolutionAmbientStateShift h)
        (K.master ⟨(p.time, r, p.position, p.velocity), hp.1, hp.2, mem_univ _⟩) =
        K.master ⟨(p.time, r, p.position, p.velocity + h), hp.1, hp.2, mem_univ _⟩ at ht
      unfold duhamelSourceIntegral
      rw [← ht, integral_map (measurable_evolutionAmbientStateShift h).aemeasurable]
      · rfl
      · exact (hg.comp (KineticPoint.continuous_mk continuous_const continuous_fst
          continuous_snd).measurable).aestronglyMeasurable
    · rename_i hn
      exact (hn hp).elim
  · rw [dite_eq_right hp]
    split
    · rename_i hs
      exact (hp hs).elim
    · rfl

/-- The finite-strip source cutoff commutes with physical position translation. -/
theorem ballSourcePotential_translation (a T : ℝ)
    (F : KineticPoint d → ℝ) (hF : Measurable F) (P : KineticPoint d) :
    ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T F
      (boundaryPositionShift h P) =
    ballSourcePotential hH hLE hd hlam hLam B hB v₀ hR a T
      (F ∘ boundaryPositionShift h) P := by
  have hg :=
    (hF.indicator (isOpen_localStrip a T v₀ R).measurableSet).comp
      (sectionTwoHomeomorph d).measurable
  have ht := boundary_duhamel_translation hH hLE hd hlam hLam B hB v₀ hR
    h T ((localStrip a T v₀ R).indicator F ∘ sectionTwoPoint) hg (sectionTwoPoint P)
  have he : ((localStrip a T v₀ R).indicator F ∘ sectionTwoPoint) ∘
      kineticVelocityShift h =
      (localStrip a T v₀ R).indicator (F ∘ boundaryPositionShift h) ∘ sectionTwoPoint := by
    funext Q
    by_cases hQ : sectionTwoPoint Q ∈ localStrip a T v₀ R
    · simp only [Function.comp_apply, indicator_of_mem hQ]
      rw [indicator_of_mem (show sectionTwoPoint (kineticVelocityShift h Q) ∈
        localStrip a T v₀ R from hQ)]
      rfl
    · simp only [Function.comp_apply, indicator_of_notMem hQ]
      rw [indicator_of_notMem (show sectionTwoPoint (kineticVelocityShift h Q) ∉
        localStrip a T v₀ R from hQ)]
  rw [he] at ht
  exact ht

/-- Position covariance of the literal smooth boundary solution. -/
theorem ballBoundarySolution_translation (a T : ℝ)
    (φ : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm))
    (hc : HasCompactSupport φ) (P : KineticPoint d) :
    ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T φ
      (boundaryPositionShift h P) =
    ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T
      (φ ∘ boundaryPositionShift h) P := by
  unfold ballBoundarySolution
  rw [ballSourcePotential_translation hH hLE hd hlam hLam B hB v₀ hR h a T _
    (boundary_probe_operator_bounded B hB φ hφ hc).1.measurable]
  congr 1
  congr 1
  funext Q
  exact (boundary_shift_operator B h φ Q).symm
end

end

section
open MeasureTheory
/-- Physical position translation preserves valid ball starts. -/
def boundaryStartShift {d : ℕ} {v₀ : Vec d} {R : ℝ}
    (h : Vec d) (P : LocalBallStart v₀ R) : LocalBallStart v₀ R :=
  ⟨boundaryPositionShift h P.1, P.2⟩

variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : SectionTwo.IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

section
variable (h : Vec d) (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})

/-- Translating the pole translates the actual ambient exit measure. -/
theorem ballExitRaw_translation :
    Measure.map (boundaryPositionShift h) (ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T) =
      ballExitRaw hH hLE hd hlam hLam B hB v₀ hR (boundaryStartShift h P) T := by
  have hmeas : Measurable (boundaryPositionShift h) :=
    (boundaryPositionHomeomorph h).measurable
  apply ballExitRaw_unique hH hLE hd hlam hLam B hB v₀ hR (boundaryStartShift h P) T
  intro φ hφ hc
  rw [integral_map hmeas.aemeasurable (boundary_probe_continuous φ hφ).aestronglyMeasurable]
  have hc' : HasCompactSupport (φ ∘ boundaryPositionShift h) :=
    hc.comp_homeomorph (boundaryPositionHomeomorph h)
  exact ((ballExitRaw_spec hH hLE hd hlam hLam B hB v₀ hR P T).2.2
    (φ ∘ boundaryPositionShift h) (boundary_shift_smooth h φ hφ) hc').trans
      (ballBoundarySolution_translation hH hLE hd hlam hLam B hB v₀ hR
        h P.1.time T.1 φ hφ hc P.1).symm

/-- Exit coordinates remove a simultaneous physical position translation. -/
theorem ballExit_translation :
    ballExit hH hLE hd hlam hLam B hB v₀ hR (boundaryStartShift h P) T =
      ballExit hH hLE hd hlam hLam B hB v₀ hR P T := by
  unfold ballExit
  rw [← ballExitRaw_translation hH hLE hd hlam hLam B hB v₀ hR h P T]
  have hmeas : Measurable (boundaryPositionShift h) :=
    (boundaryPositionHomeomorph h).measurable
  rw [Measure.map_map (continuous_exitCoordinates _ _).measurable hmeas]
  congr 1
  funext Q
  simp only [Function.comp_apply, exitCoordinates, boundaryStartShift, boundaryPositionShift,
    add_sub_add_right_eq_sub]
end

end

section
open MeasureTheory SectionTwo Evolution TheoremA Parabolic
open scoped Topology
/-- A bounded smooth subsolution is ordered by its terminal and lateral traces. -/
theorem cone_bounded_subsolution_comparison {d : ℕ} {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (a T : ℝ) (haT : a < T) (v₀ : Vec d) (R : ℝ)
    (u : KineticPoint d → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' localStrip a T v₀ R))
    (he : ∀ P ∈ localStrip a T v₀ R,
      0 ≤ forwardKineticOperator (ofTimeVelocityCoefficient B) u P)
    (hc : ContinuousOn u (localClosedStrip a T v₀ R))
    (hb : ∃ M : ℝ, ∀ P ∈ localClosedStrip a T v₀ R, |u P| ≤ M)
    (c : ℝ) (htr : ∀ P ∈ localTrace a T v₀ R, u P ≤ c) :
    ∀ P ∈ localClosedStrip a T v₀ R, u P ≤ c := by
  obtain ⟨M, hM⟩ := hb
  have hopen : ∀ P ∈ localStrip a T v₀ R, u P ≤ c := by
    intro P hP
    let s := (a + P.time) / 2
    have has : a < s := by dsimp [s]; linarith only [hP.1]
    have hsP : s < P.time := by dsimp [s]; linarith only [hP.1]
    have hmclosed : MapsTo sectionTwoPoint
        (movingClosedSlab (euclideanBall v₀ R) (fun _ => 0) s T)
        (localClosedStrip a T v₀ R) := by
      intro Q hQ
      refine ⟨has.le.trans hQ.1, hQ.2.1, ?_⟩
      simpa only [mem_closure_movingDomain_iff, sub_zero, sectionTwoPoint] using hQ.2.2
    have hmactive : MapsTo sectionTwoPoint
        (movingActiveSlab (euclideanBall v₀ R) (fun _ => 0) s T)
        (localStrip a T v₀ R) := by
      intro Q hQ
      refine ⟨has.trans_le hQ.1, hQ.2.1, ?_⟩
      simpa only [mem_movingDomain_iff, mem_translateSet_iff_sub_mem, sub_zero,
        sectionTwoPoint] using hQ.2.2
    have hreg (Q : KineticPoint d)
        (hQ : Q ∈ movingActiveSlab (euclideanBall v₀ R) (fun _ => 0) s T) :
        IsSliceRegularAt (u ∘ sectionTwoPoint) Q :=
      boundary_swapped_slice_regular (isOpen_localStrip a T v₀ R) hu Q (hmactive hQ)
    have hmax := growth_comparison (isOpen_euclideanBall v₀ R) continuous_const
      hB.1 (sectionTwoCoefficient_fullBounds lam Lam B hB).2.2
      (identityDrift_bounds d).1 (le_refl 0) zero_le_one
      (a := s) (T := T) (u := fun Q => u (sectionTwoPoint Q) - c)
      ⟨M + |c|, fun Q hQ => by
        have hbQ := le_of_abs_le (hM _ (hmclosed hQ))
        have hcc := neg_le_abs c
        linarith only [hbQ, hcc]⟩
      ((hc.comp (continuous_sectionTwoPoint d).continuousOn hmclosed).sub continuousOn_const)
      (fun Q hQ => (hreg Q hQ).sub (IsSliceRegularAt.const c Q))
      (fun Q hQ => by
        change 0 ≤ viscousTransportedOperator (zIndependentCoefficient B) (identityDrift d) 0
          (fun Q => (u ∘ sectionTwoPoint) Q - (fun _ : KineticPoint d => c) Q) Q
        rw [viscousTransportedOperator_sub (hreg Q hQ) (IsSliceRegularAt.const c Q),
          viscousTransportedOperator_zero, viscousTransportedOperator_const]
        have hop := he _ (hmactive hQ)
        rw [forwardKineticOperator_eq_lop_identity] at hop
        change 0 ≤ transportedForwardOperator (zIndependentCoefficient B) (identityDrift d)
          (u ∘ sectionTwoPoint) Q at hop
        simpa only [sub_zero] using hop)
      (fun Q hQ hqt => by
        apply sub_nonpos.mpr
        apply htr
        refine Or.inl ⟨hqt, ?_⟩
        exact (hmclosed hQ).2.2)
      (fun Q hQ hqv => by
        apply sub_nonpos.mpr
        apply htr
        refine Or.inr ⟨(hmclosed hQ).1, (hmclosed hQ).2.1, ?_⟩
        simpa only [movingDomain, translateSet_zero, sectionTwoPoint] using hqv)
    have hQ : sectionTwoPoint P ∈
        movingClosedSlab (euclideanBall v₀ R) (fun _ => 0) s T := by
      refine ⟨hsP.le, hP.2.1.le, ?_⟩
      simpa only [mem_closure_movingDomain_iff, sub_zero, sectionTwoPoint] using
        subset_closure hP.2.2
    exact sub_nonpos.mp (hmax _ hQ)
  have hcl := le_on_closure hopen
    (by rwa [closure_localStrip haT]) continuousOn_const
  intro P hP
  exact hcl (by rwa [closure_localStrip haT])
end

section
open Parabolic
section
variable {d : ℕ}

/-- Continuous linear dot product with a fixed raw Euclidean vector. -/
def coneDotLinear (e : Vec d) : Vec d →L[ℝ] ℝ :=
  ∑ i, e i • ContinuousLinearMap.proj i

/-- The dot-product functional uses exactly the finite Euclidean sum. -/
theorem coneDotLinear_apply (e x : Vec d) :
    coneDotLinear e x = vecDot e x := by
  simp only [coneDotLinear, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, vecDot]

/-- An affine physical transport coordinate. -/
def coneCoordinate (α : ℝ) (e : Vec d) (γ : ℝ) (P : KineticPoint d) : ℝ :=
  α * P.time + vecDot e P.position + γ

/-- The bounded transition of an affine transport coordinate is globally smooth. -/
theorem coneProbe_smooth (α : ℝ) (e : Vec d) (γ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) ((expNegInvGlue ∘ coneCoordinate α e γ) ∘
      (KineticPoint.equivProd d).symm) := by
  apply expNegInvGlue.contDiff.comp
  change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec d × Vec d =>
    α * x.1 + vecDot e x.2.1 + γ)
  unfold vecDot
  fun_prop

/-- The transport probe has zero velocity Hessian and the exact directional operator. -/
theorem coneProbe_operator (B : CoefficientField d)
    (α : ℝ) (e : Vec d) (γ : ℝ) (P : KineticPoint d) :
    forwardKineticOperator (ofTimeVelocityCoefficient B)
      (expNegInvGlue ∘ coneCoordinate α e γ) P =
      (α + vecDot P.velocity e) *
        deriv expNegInvGlue (coneCoordinate α e γ P) := by
  let χ := expNegInvGlue
  have hd (x : ℝ) :=
    (expNegInvGlue.contDiff : ContDiff ℝ (⊤ : ℕ∞) expNegInvGlue).differentiable
      (by simp) x
  have ht : kineticTimeDerivative (χ ∘ coneCoordinate α e γ) P =
      deriv χ (coneCoordinate α e γ P) * α := by
    have hh := (hd _).hasDerivAt.comp P.time
      ((((hasDerivAt_id P.time).const_mul α).add_const (vecDot e P.position)).add_const γ)
    simpa only [kineticTimeDerivative, coneCoordinate, Function.comp_apply, id_eq, mul_one]
      using! hh.deriv
  have hx : kineticPositionGradient (χ ∘ coneCoordinate α e γ) P =
      (deriv χ (coneCoordinate α e γ P)) • e := by
    have hh₀ := (hd (α * P.time + coneDotLinear e P.position + γ)).hasDerivAt
      |>.comp_hasFDerivAt P.position
        (((coneDotLinear e).hasFDerivAt.const_add (α * P.time)).add_const γ)
    have hh : HasFDerivAt
        (χ ∘ (fun x => α * P.time + coneDotLinear e x + γ))
        (deriv χ (coneCoordinate α e γ P) • coneDotLinear e) P.position := by
      simpa only [coneCoordinate, coneDotLinear_apply] using! hh₀
    have heq : (fun x : Vec d => χ (α * P.time + vecDot e x + γ)) =
        χ ∘ (fun x => α * P.time + coneDotLinear e x + γ) := by
      funext x
      rw [Function.comp_apply, coneDotLinear_apply]
    funext i
    simp only [kineticPositionGradient, classicalGradient_apply]
    change fderiv ℝ (fun x : Vec d => χ (α * P.time + vecDot e x + γ))
      P.position (basisVec i) = _
    rw [heq, hh.fderiv]
    simp [coneDotLinear, basisVec, Pi.smul_apply, Pi.single_apply]
  have hv : kineticVelocityHessian (χ ∘ coneCoordinate α e γ) P = 0 := by
    unfold kineticVelocityHessian
    change (fun i j => (fderiv ℝ (fun v : Vec d =>
      classicalGradient (fun _ : Vec d => χ (coneCoordinate α e γ P)) v)
        P.velocity (basisVec i)) j) = 0
    have hg : (fun v : Vec d =>
        classicalGradient (fun _ : Vec d => χ (coneCoordinate α e γ P)) v) =
        fun _ => 0 := funext (fun v => classicalGradient_const _ v)
    rw [hg]
    have hf : fderiv ℝ (fun _ : Vec d => (0 : Vec d)) P.velocity = 0 :=
      congrFun (fderiv_const (0 : Vec d)) P.velocity
    rw [hf]
    rfl

  rw [forwardKineticOperator_apply, ht, hx, hv]
  simp only [matrixContraction, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  simp only [vecDot, Pi.smul_apply, smul_eq_mul]
  have he (i : Fin d) : P.velocity i * (deriv χ (coneCoordinate α e γ P) * e i) =
      (P.velocity i * e i) * deriv χ (coneCoordinate α e γ P) := by ring
  simp_rw [he]
  rw [← Finset.sum_mul]
  dsimp only [χ]
  ring

end

/-- The smooth transition is nonnegative and at most one. -/
theorem coneProbe_transition_bound (x : ℝ) :
    0 ≤ expNegInvGlue x ∧ expNegInvGlue x ≤ 1 := by
  refine ⟨expNegInvGlue.nonneg x, ?_⟩
  by_cases hx : x ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hx]
    exact zero_le_one
  · rw [expNegInvGlue, ite_eq_right hx]
    exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (inv_nonneg.mpr (not_le.mp hx).le))

/-- Nonpositive transport speed makes the bounded probe a supersolution. -/
theorem coneProbe_operator_nonpos
    (α : ℝ) (e : Vec d) (γ : ℝ) (P : KineticPoint d)
    (hdir : α + vecDot P.velocity e ≤ 0) :
    forwardKineticOperator (ofTimeVelocityCoefficient B)
      (expNegInvGlue ∘ coneCoordinate α e γ) P ≤ 0 := by
  rw [coneProbe_operator]
  have hn : 0 ≤ deriv expNegInvGlue (coneCoordinate α e γ P) :=
    expNegInvGlue.monotone.deriv_nonneg
  exact mul_nonpos_of_nonpos_of_nonneg hdir hn
end

section
open MeasureTheory Parabolic SectionTwo TheoremA
/-- Smooth physical differences obey the literal operator subtraction identity. -/
theorem cone_forward_sub
    {D : Set (KineticPoint d)} (hD : IsOpen D) (u v : KineticPoint d → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' D))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' D)) (P : KineticPoint d) (hP : P ∈ D) :
    forwardKineticOperator (ofTimeVelocityCoefficient B) (fun Q => u Q - v Q) P =
      forwardKineticOperator (ofTimeVelocityCoefficient B) u P -
        forwardKineticOperator (ofTimeVelocityCoefficient B) v P := by
  have hur := boundary_swapped_slice_regular hD hu (sectionTwoPoint P) hP
  have hvr := boundary_swapped_slice_regular hD hv (sectionTwoPoint P) hP
  rw [forwardKineticOperator_eq_lop_identity B (fun Q => u Q - v Q),
    forwardKineticOperator_eq_lop_identity B u, forwardKineticOperator_eq_lop_identity B v]
  simpa using!
    (viscousTransportedOperator_sub (B := zIndependentCoefficient B)
      (b := identityDrift d) (ε := 0) hur hvr)

/-- A bounded smooth supersolution dominates the actual boundary-solution value. -/
theorem cone_boundarySolution_le_supersolution
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (a T : ℝ) (haT : a < T) (φ v : KineticPoint d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (KineticPoint.equivProd d).symm))
    (hc : HasCompactSupport φ)
    (hv : ContDiff ℝ (⊤ : ℕ∞) (v ∘ (KineticPoint.equivProd d).symm))
    (hb : ∃ M : ℝ, ∀ P ∈ localClosedStrip a T v₀ R, |v P| ≤ M)
    (hop : ∀ P ∈ localStrip a T v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B) v P ≤ 0)
    (htr : ∀ P ∈ localTrace a T v₀ R, φ P ≤ v P) :
    ∀ P ∈ localClosedStrip a T v₀ R,
      ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T φ P ≤ v P := by
  let E := ballBoundarySolution hH hLE hd hlam hLam B hB v₀ hR a T φ
  obtain ⟨hs, he, hEc, hEt⟩ :=
    ballBoundarySolution_smooth_traces hH hLE hd hlam hLam B hB v₀ hR a T haT φ hφ hc
  obtain ⟨C, hC⟩ := ballBoundarySolution_bounded hH hLE hd hlam hLam B hB v₀ hR
    a T haT φ hφ hc
  obtain ⟨M, hM⟩ := hb
  have hvc := boundary_probe_continuous v hv
  have hm := cone_bounded_subsolution_comparison B hB a T haT v₀ R
    (fun P => E P - v P) (hs.sub hv.contDiffOn) (fun P hP => by
      rw [cone_forward_sub B (isOpen_localStrip a T v₀ R) E v hs hv.contDiffOn P hP,
        he P hP]
      exact sub_nonneg.mpr (hop P hP))
    (hEc.sub hvc.continuousOn)
    ⟨C + M, fun P hP => (abs_sub (E P) (v P)).trans
      (add_le_add (hC P hP) (hM P hP))⟩ 0 (fun P hP => by
        rw [show E P = φ P from hEt hP]
        exact sub_nonpos.mpr (htr P hP))
  intro P hP
  exact sub_nonpos.mp (hm P hP)
end

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
