module

public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open PDE Filter
open MeasureTheory Set

variable {d : ℕ}

section
open HypoellipticAleksandrov.Parabolic
open scoped ENNReal MatrixOrder ProbabilityTheory
/-- Case W is the whole diffused-coordinate space. -/
def wholeSpace (d : ℕ) : Set (Vec d) := univ

/-- Case W has identity transport. -/
def identityDrift (d : ℕ) : Vec d → Vec d := id

/-- The literal Section 2 smooth, symmetric, elliptic coefficient premises. -/
def IsSectionTwoCoefficient (lam Lam : ℝ) (B : CoefficientField d) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧
    IsSmoothFullKineticCoefficient (zIndependentCoefficient B) ∧
    IsSymmetricCoefficient B ∧ HasLowerEllipticity lam B ∧ HasUpperEllipticity Lam B

/-- The two source transport bounds, using explicit Euclidean geometry. -/
def HasTransportBounds (m L_b : ℝ) (b : Vec d → Vec d) : Prop :=
  HasEuclideanLipschitzDrift L_b b ∧ HasUnitDirectionDriftCoercivity m b

/-- The literal transported operator, with KineticPoint read as (sigma,v,z). -/
abbrev lop {d : ℕ} (B : CoefficientField d) (b : Vec d → Vec d)
    (u : KineticPoint d → ℝ) (q : KineticPoint d) : ℝ :=
  transportedForwardOperatorOfTimeDiffusedCoefficient B b u q

/-- A supplied family's exact classical-data and integral-representation clauses.

These are source characterizations, not additional hypotheses on the source theorem.
-/
def RealizesTerminalEvolution (Ω : Set (Vec d))
    (γ : ℝ → Vec d) (hΩ : MeasurableSet Ω)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ) : Prop :=
  (∀ τ (F : BoundedBorel (EvolutionAmbientState d)),
    IsSmoothCompactTerminalDatum Ω γ τ F →
    ∃ u : KineticPoint d → ℝ,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      (∀ σ (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ),
        u ⟨σ, p.1.1, p.1.2⟩ = S σ τ hστ (terminalStateDatum F) p) ∧
      (∀ v, IsClassicalTerminalSolution Ω γ B b τ F v →
        EqOn v u (evolutionPastClosedCylinder Ω γ τ))) ∧
  (∀ σ τ (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
      (f : BoundedBorel (EvolutionState Ω γ τ)),
    S σ τ hστ f p = ∫ q, f q ∂K.fiberKernel hΩ σ τ hστ p) ∧
  K.HasEndpoint hΩ ∧ K.HasComposition hΩ

/-- Rescaled diffused domain, without a default outside the domain. -/
def scaledDomain (D : Set (Vec d)) (v₀ : Vec d) (r : {r : ℝ // 0 < r}) :
    Set (Vec d) := {Y | v₀ + r.1 • Y ∈ D}

/-- Literal rescaled coefficient. -/
def scaledCoefficient (B : CoefficientField d) (σ₀ : ℝ)
    (v₀ : Vec d) (r : {r : ℝ // 0 < r}) : CoefficientField d :=
  fun τ Y => B (σ₀ + r.1 ^ 2 * τ) (v₀ + r.1 • Y)

/-- Literal rescaled transport; source carrier includes only positive radii. -/
def scaledDrift (b : Vec d → Vec d) (v₀ : Vec d)
    (r : {r : ℝ // 0 < r}) : Vec d → Vec d :=
  fun Y => r.1⁻¹ • (b (v₀ + r.1 • Y) - b v₀)

/-- Identity transport has the source constants m=L_b=1. -/
theorem identityDrift_bounds (d : ℕ) : HasTransportBounds 1 1 (identityDrift d) := by
  constructor
  · intro y y'
    simp only [identityDrift, id_eq, one_mul, le_refl]
  · intro y ξ hξ
    change 1 ≤ vecDot ξ ((fderiv ℝ id y) ξ)
    rw [fderiv_id, ContinuousLinearMap.id_apply]
    change 1 ≤ vecNormSq ξ
    rw [← vecEuclideanNorm_sq, hξ]
    norm_num

/-- The Section 2 coefficient predicates supply the hypotheses of the full-coefficient statements.
-/
theorem sectionTwoCoefficient_fullBounds (lam Lam : ℝ)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B) :
    IsSmoothFullKineticCoefficient (zIndependentCoefficient B) ∧
      IsSymmetricFullKineticCoefficient (zIndependentCoefficient B) ∧
      HasEverywhereLoewnerBounds lam Lam (zIndependentCoefficient B) := by
  rcases hB with ⟨hpos, hle, hsmooth, hsymm, hlower, hupper⟩
  exact ⟨hsmooth, fun σ y z => hsymm σ y,
    fun σ y z => ⟨hlower σ y, hupper σ y⟩⟩

/-- Positive dilation and transport subtraction preserve identity drift. -/
theorem scaledDrift_identity (v₀ : Vec d)
    (r : {r : ℝ // 0 < r}) : scaledDrift (identityDrift d) v₀ r = identityDrift d := by
  funext Y
  simp only [scaledDrift, identityDrift, id_eq, add_sub_cancel_left,
    smul_smul, inv_mul_cancel₀ (ne_of_gt r.2), one_smul]

/-- Whole space discharges the source admissibility premise. -/
theorem wholeSpace_admissible (d : ℕ) : IsAdmissibleEvolutionDomain (wholeSpace d) :=
  Or.inl rfl

/-- The stationary whole-space curve discharges the piecewise smoothness premise. -/
theorem zeroCurve_piecewiseC1 (d : ℕ) :
    IsContinuousPiecewiseC1 (fun _ : ℝ => (0 : Vec d)) := by
  refine ⟨continuous_const, ?_⟩
  intro a b hab
  refine ⟨0, ![a, b], ?_, rfl, rfl, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    exact contDiff_const.contDiffOn

/-- Identity transport is smooth, rather than requiring analyticity. -/
theorem identityDrift_smooth (d : ℕ) : IsSmoothDrift (identityDrift d) := contDiff_id

/-- The stationary case W has the literal whole-space fiber. -/
theorem movingDomain_wholeSpace (d : ℕ) (σ : ℝ) :
    movingDomain (wholeSpace d) (fun _ => 0) σ = univ := by
  simp [movingDomain, wholeSpace, translateSet]

/-- Remove only the whole-space membership proof, preserving the Euclidean carrier. -/
def wholeSpacePositionEquiv (d : ℕ) (σ : ℝ) :
    EvolutionPosition (wholeSpace d) (fun _ => 0) σ ≃ᵐ Vec d where
  toFun := Subtype.val
  invFun := fun y => ⟨y, by simp [movingDomain, wholeSpace, translateSet]⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := measurable_subtype_coe
  measurable_invFun := measurable_id.subtype_mk

/-- Every ordered whole-space point gives a valid query; there is no default query. -/
def wholeSpaceQuery (σ τ : ℝ) (hστ : σ ≤ τ) (v z : Vec d) :
    EvolutionQuery (wholeSpace d) (fun _ => 0) :=
  ⟨(σ, (τ, (v, z))), hστ, by simp [evolutionStateSet, movingDomain,
    wholeSpace, translateSet]⟩

/-- Affine coefficient rescaling preserves the original ellipticity constants. -/
theorem scaledCoefficient_sectionTwo (lam Lam : ℝ) (B : CoefficientField d)
    (hB : IsSectionTwoCoefficient lam Lam B) (σ₀ : ℝ) (v₀ : Vec d)
    (r : {r : ℝ // 0 < r}) :
    IsSectionTwoCoefficient lam Lam (scaledCoefficient B σ₀ v₀ r) := by
  rcases hB with ⟨hpos, hle, hsmooth, hsymm, hlower, hupper⟩
  refine ⟨hpos, hle, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact (hsmooth i j).comp (by
      fun_prop : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Vec d × Vec d) =>
          (σ₀ + r.1 ^ 2 * q.1, (v₀ + r.1 • q.2.1, q.2.2))))
  · intro σ y
    exact hsymm _ _
  · intro σ y
    exact hlower _ _
  · intro σ y
    exact hupper _ _

/-- Exact translation clause of the terminal evolution statement, after z independence.
Only use this clause for z-independent coefficients; general coefficients do not supply it.
-/
def IsTranslationCovariantEvolution (Ω : Set (Vec d))
    (γ : ℝ → Vec d) (hΩ : MeasurableSet Ω) (K : MovingFiberKernel Ω γ) : Prop :=
  ∀ (σ τ : ℝ) (hστ : σ ≤ τ) (h : Vec d) (p : EvolutionState Ω γ σ),
    Measure.map (evolutionStateShift Ω γ τ h) (K.fiberKernel hΩ σ τ hστ p) =
      K.fiberKernel hΩ σ τ hστ (evolutionStateShift Ω γ σ h p)

/-- Exact domain-monotonicity implication, including its entire primed antecedent. -/
def IsDomainMonotoneEvolution (Ω : Set (Vec d)) (γ : ℝ → Vec d)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (K : MovingFiberKernel Ω γ) : Prop :=
(∀ (Ω' : Set (Vec d)) (γ' : ℝ → Vec d)
            (hΩ' : IsAdmissibleEvolutionDomain Ω')
            (hγ' : IsContinuousPiecewiseC1 γ')
            (hsub : ∀ σ, movingDomain Ω' γ' σ ⊆
              movingDomain Ω γ σ)
            (P' : TerminalOperatorFamily Ω' γ')
            (K' : MovingFiberKernel Ω' γ'),
          ((∀ (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState d)),
              IsSmoothCompactTerminalDatum Ω' γ' τ F →
                ∃ u : KineticPoint d → ℝ,
                  IsClassicalTerminalSolution Ω' γ' B b τ F u ∧
                  (∀ (σ : ℝ) (hστ : σ ≤ τ)
                      (p : EvolutionState Ω' γ' σ),
                    u ⟨σ, p.1.1, p.1.2⟩ =
                      P' σ τ hστ (terminalStateDatum F) p) ∧
                  (∀ v : KineticPoint d → ℝ,
                    IsClassicalTerminalSolution Ω' γ' B b τ F v →
                      EqOn v u (evolutionPastClosedCylinder Ω' γ' τ)))) ∧
           (∀ (σ : ℝ),
             P' σ σ le_rfl =
               (LinearMap.id :
                 BoundedBorel (EvolutionState Ω' γ' σ) →ₗ[ℝ]
                   BoundedBorel (EvolutionState Ω' γ' σ))) ∧
           (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
               (f : BoundedBorel (EvolutionState Ω' γ' τ)),
             0 ≤ f → 0 ≤ P' σ τ hστ f) ∧
           (∀ (σ τ : ℝ) (hστ : σ ≤ τ),
             P' σ τ hστ (1 : BoundedBorel (EvolutionState Ω' γ' τ)) ≤
               (1 : BoundedBorel (EvolutionState Ω' γ' σ))) ∧
           (∀ (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ),
             P' σ τ (hσr.trans hrτ) =
               (P' σ r hσr).comp (P' r τ hrτ)) ∧
           (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
               (p : EvolutionState Ω' γ' σ)
               (f : BoundedBorel (EvolutionState Ω' γ' τ)),
             P' σ τ hστ f p =
               ∫ q, f q ∂(K'.fiberKernel
                 (measurableSet_of_isAdmissibleEvolutionDomain hΩ')
                 σ τ hστ p)) ∧
           MovingFiberKernel.HasEndpoint K'
             (measurableSet_of_isAdmissibleEvolutionDomain hΩ') ∧
           MovingFiberKernel.HasComposition K'
             (measurableSet_of_isAdmissibleEvolutionDomain hΩ') →
          MovingFiberKernel.IsZeroExtensionDominatedBy K' K hsub)

/-- Exact parabolic clause, retaining one shared Q and every requirement of the terminal evolution
statement. -/
def HasParabolicMarginalBundle (Ω : Set (Vec d)) (γ : ℝ → Vec d)
    (hΩ : MeasurableSet Ω) (B : FullKineticCoefficient d)
    (K : MovingFiberKernel Ω γ) : Prop :=
(∀ (hBz : ∀ (σ : ℝ) (y z z' : Vec d),
              B σ y z = B σ y z'),
          ∃ Q : ParabolicOperatorFamily Ω γ,
            (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
                (y : EvolutionPosition Ω γ σ) (z : Vec d),
              parabolicMarginalKernel K
                  hΩ
                  σ τ hστ y =
                K.fiberFirstMarginal
                  hΩ
                  σ τ hστ (evolutionStateOfPosition Ω γ σ y z)) ∧
            (∀ (σ : ℝ),
              Q σ σ le_rfl =
                (LinearMap.id :
                  BoundedBorel (EvolutionPosition Ω γ σ) →ₗ[ℝ]
                    BoundedBorel (EvolutionPosition Ω γ σ))) ∧
            (∀ (σ : ℝ) (τ : ℝ) (hστ : σ ≤ τ)
                (f : BoundedBorel (EvolutionPosition Ω γ τ)),
              0 ≤ f → 0 ≤ Q σ τ hστ f) ∧
            (∀ (σ τ : ℝ) (hστ : σ ≤ τ),
              Q σ τ hστ (1 : BoundedBorel (EvolutionPosition Ω γ τ)) ≤
                (1 : BoundedBorel (EvolutionPosition Ω γ σ))) ∧
            (∀ (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ),
              Q σ τ (hσr.trans hrτ) =
                (Q σ r hσr).comp (Q r τ hrτ)) ∧
            (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
                (y : EvolutionPosition Ω γ σ)
                (f : BoundedBorel (EvolutionPosition Ω γ τ)),
              Q σ τ hστ f y =
                ∫ y', f y' ∂(parabolicMarginalKernel K
                  hΩ
                  σ τ hστ y)) ∧
            (∀ (E : Set (Vec d)) (hE : MeasurableSet E),
              Measurable (fun q : ParabolicEvolutionQuery Ω γ =>
                parabolicMarginalAmbientMeasure K
                  hΩ q E)) ∧
            (∀ (σ : ℝ),
              parabolicMarginalKernel K
                hΩ
                σ σ le_rfl =
                (ProbabilityTheory.Kernel.id :
                  ProbabilityTheory.Kernel
                    (EvolutionPosition Ω γ σ) (EvolutionPosition Ω γ σ))) ∧
            (∀ (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ),
              parabolicMarginalKernel K
                  hΩ
                  σ τ (hσr.trans hrτ) =
                parabolicMarginalKernel K
                  hΩ
                  r τ hrτ ∘ₖ
                parabolicMarginalKernel K
                  hΩ
                  σ r hσr) ∧
            (∀ (τ : ℝ) (F : BoundedBorel (Vec d)),
              ParabolicProbe.IsSmoothCompactScalarTerminalDatum
                  Ω γ τ F →
                ∃ V : TimeVelocity d → ℝ,
                  ParabolicProbe.IsClassicalScalarTerminalSolution
                    Ω γ B τ F V ∧
                  (∀ (σ : ℝ) (hστ : σ ≤ τ)
                      (y : EvolutionPosition Ω γ σ),
                    V (σ, y.1) =
                      Q σ τ hστ (terminalPositionDatum F) y) ∧
                  (∀ W : TimeVelocity d → ℝ,
                    ParabolicProbe.IsClassicalScalarTerminalSolution
                      Ω γ B τ F W →
                      EqOn W V
                        (ParabolicProbe.scalarPastClosedCylinder Ω γ τ))))

/-- A bounded Borel function is integrable against every finite measure. -/
theorem boundedBorel_integrable {α : Type*} [MeasurableSpace α]
    (f : BoundedBorel α) (μ : Measure α) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC, hbound⟩ := f.exists_bound
  exact Integrable.mono' (integrable_const C) f.measurable.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hbound x))

/-- Realization implies positivity on every bounded Borel datum. -/
theorem realizes_positive {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (hΩ : MeasurableSet Ω) (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (h : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (f : BoundedBorel (EvolutionState Ω γ τ))
    (hf : 0 ≤ f) : 0 ≤ S σ τ hστ f := by
  change ∀ p, 0 ≤ S σ τ hστ f p
  intro p
  rw [h.2.1 σ τ hστ p f]
  exact integral_nonneg (fun q => hf q)

/-- Realization implies the source sub-Markov contraction. -/
theorem realizes_contraction {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (hΩ : MeasurableSet Ω) (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (h : RealizesTerminalEvolution Ω γ hΩ B b S K) (σ τ : ℝ) (hστ : σ ≤ τ) :
    S σ τ hστ (1 : BoundedBorel (EvolutionState Ω γ τ)) ≤
      (1 : BoundedBorel (EvolutionState Ω γ σ)) := by
  change ∀ p, S σ τ hστ 1 p ≤ 1
  intro p
  rw [h.2.1 σ τ hστ p 1]
  simp only [BoundedBorel.one_apply, integral_const, smul_eq_mul, mul_one, measureReal_def]
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (K.fiberKernel_mass_le_one hΩ σ τ hστ p)

/-- Realization implies the same shared operator family's composition law. -/
theorem realizes_composition {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (hΩ : MeasurableSet Ω) (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (h : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) :
    S σ τ (hσr.trans hrτ) = (S σ r hσr).comp (S r τ hrτ) := by
  have : ProbabilityTheory.IsFiniteKernel (K.fiberKernel hΩ σ r hσr) :=
    ⟨1, by norm_num, K.fiberKernel_mass_le_one hΩ σ r hσr⟩
  have : ProbabilityTheory.IsFiniteKernel (K.fiberKernel hΩ r τ hrτ) :=
    ⟨1, by norm_num, K.fiberKernel_mass_le_one hΩ r τ hrτ⟩
  apply LinearMap.ext
  intro f
  apply BoundedBorel.ext
  intro p
  rw [h.2.1 σ τ (hσr.trans hrτ) p f, h.2.2.2 σ r τ hσr hrτ]
  rw [ProbabilityTheory.Kernel.integral_comp (boundedBorel_integrable f _)]
  change _ = S σ r hσr (S r τ hrτ f) p
  rw [h.2.1 σ r hσr p (S r τ hrτ f)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun q => (h.2.1 r τ hrτ q f).symm)

/-- Realization implies the endpoint operator identity needed by monotonicity. -/
theorem realizes_endpoint {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (hΩ : MeasurableSet Ω) (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (h : RealizesTerminalEvolution Ω γ hΩ B b S K) (σ : ℝ) :
    S σ σ le_rfl = (LinearMap.id : BoundedBorel (EvolutionState Ω γ σ) →ₗ[ℝ]
      BoundedBorel (EvolutionState Ω γ σ)) := by
  apply LinearMap.ext
  intro f
  apply BoundedBorel.ext
  intro p
  rw [h.2.1 σ σ le_rfl p f, h.2.2.1 σ]
  simp only [ProbabilityTheory.Kernel.id_apply, integral_dirac, LinearMap.id_apply]

/-- The exact monotonicity clause applies to any supplied primed realization. -/
theorem domainMonotone_of_realizes {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (K : MovingFiberKernel Ω γ) (hmono : IsDomainMonotoneEvolution Ω γ B b K)
    (Ω' : Set (Vec d)) (γ' : ℝ → Vec d)
    (hΩ' : IsAdmissibleEvolutionDomain Ω') (hγ' : IsContinuousPiecewiseC1 γ')
    (hsub : ∀ σ, movingDomain Ω' γ' σ ⊆ movingDomain Ω γ σ)
    (S' : TerminalOperatorFamily Ω' γ') (K' : MovingFiberKernel Ω' γ')
    (h' : RealizesTerminalEvolution Ω' γ'
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ') B b S' K') :
    MovingFiberKernel.IsZeroExtensionDominatedBy K' K hsub := by
  let hΩm := measurableSet_of_isAdmissibleEvolutionDomain hΩ'
  exact hmono Ω' γ' hΩ' hγ' hsub S' K'
    ⟨h'.1, realizes_endpoint hΩm B b S' K' h',
      fun σ τ hστ f hf => realizes_positive hΩm B b S' K' h' σ τ hστ f hf,
      realizes_contraction hΩm B b S' K' h',
      realizes_composition hΩm B b S' K' h', h'.2.1, h'.2.2.1, h'.2.2.2⟩
end

section
open scoped ENNReal
/-- Positive elapsed times strictly below a finite or infinite horizon. -/
abbrev ElapsedTime (S : ℝ≥0∞) := {τ : ℝ // 0 < τ ∧ ENNReal.ofReal τ < S}

/-- Elapsed-time Lebesgue measure on its literal interval subtype. -/
def elapsedVolume (S : ℝ≥0∞) : Measure (ElapsedTime S) :=
  Measure.comap Subtype.val volume

/-- The literal ordered query at a positive elapsed time. -/
def elapsedQuery {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (σ₀ : ℝ) (p : EvolutionState Ω γ σ₀) {S : ℝ≥0∞} (τ : ElapsedTime S) :
    EvolutionQuery Ω γ :=
  ⟨(σ₀, (σ₀ + τ.1, p.1)), le_add_of_nonneg_right τ.2.1.le, p.2⟩

/-- The elapsed-time carrier is a Borel subset, even at an infinite horizon. -/
theorem measurableSet_elapsedTime (S : ℝ≥0∞) :
    MeasurableSet {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < S} :=
  measurableSet_Ioi.inter (ENNReal.measurable_ofReal measurableSet_Iio)

/-- Comap on this subtype is ordinary Lebesgue measure of its image. -/
theorem elapsedVolume_apply (S : ℝ≥0∞) (s : Set (ElapsedTime S))
    (hs : MeasurableSet s) : elapsedVolume S s = volume (Subtype.val '' s) := by
  exact (MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime S)).comap_apply volume s

/-- Elapsed Lebesgue measure is sigma finite for every horizon, including infinity. -/
instance elapsedVolume_sigmaFinite (S : ℝ≥0∞) : SigmaFinite (elapsedVolume S) := by
  apply SigmaFinite.of_map (elapsedVolume S)
    (f := (Subtype.val : ElapsedTime S → ℝ)) measurable_subtype_coe.aemeasurable
  have heq : (elapsedVolume S).map (Subtype.val : ElapsedTime S → ℝ) =
      volume.restrict {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < S} := by
    exact map_comap_subtype_coe (measurableSet_elapsedTime S) volume
  rw [heq]
  infer_instance

/-- The Green construction has an s-finite elapsed measure for every horizon. -/
instance elapsedVolume_sFinite (S : ℝ≥0∞) : SFinite (elapsedVolume S) := inferInstance

section
variable {T S : ℝ≥0∞} (hTS : T ≤ S)
include hTS

/-- The literal inclusion of a shorter elapsed-time carrier. -/
def elapsedInclusion : ElapsedTime T → ElapsedTime S :=
  fun τ => ⟨τ.1, τ.2.1, τ.2.2.trans_le hTS⟩


/-- The shorter-horizon inclusion is measurable. -/
theorem measurable_elapsedInclusion :
    Measurable (elapsedInclusion hTS) := measurable_subtype_coe.subtype_mk

/-- Horizon inclusion pushes Lebesgue measure to its exact time restriction. -/
theorem elapsedInclusion_map :
    (elapsedVolume T).map (elapsedInclusion hTS) =
      (elapsedVolume S).restrict {τ | ENNReal.ofReal τ.1 < T} := by
  have ht : MeasurableSet {τ : ElapsedTime S | ENNReal.ofReal τ.1 < T} :=
    (ENNReal.measurable_ofReal.comp measurable_subtype_coe) measurableSet_Iio
  ext A hA
  rw [Measure.map_apply (measurable_elapsedInclusion hTS) hA,
    elapsedVolume_apply T _ ((measurable_elapsedInclusion hTS) hA),
    Measure.restrict_apply hA, elapsedVolume_apply S _ (hA.inter ht)]
  congr 1
  ext t
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨elapsedInclusion hTS τ, ⟨hτ, τ.2.2⟩, rfl⟩
  · rintro ⟨τ, ⟨hτ, htτ⟩, rfl⟩
    exact ⟨⟨τ.1, τ.2.1, htτ⟩, hτ, rfl⟩

end

/-- Finite elapsed-time volume is exactly the unnormalized horizon length. -/
theorem elapsedVolume_univ (S : ℝ) (hS : 0 < S) :
    elapsedVolume (ENNReal.ofReal S) univ = ENNReal.ofReal S := by
  rw [elapsedVolume_apply _ _ MeasurableSet.univ]
  have himage : (Subtype.val : ElapsedTime (ENNReal.ofReal S) → ℝ) '' univ =
      {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < ENNReal.ofReal S} := by
    ext τ
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact t.2
    · intro ht
      exact ⟨⟨τ, ht⟩, mem_univ _, rfl⟩
  rw [himage]
  have he : {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < ENNReal.ofReal S} = Ioo 0 S := by
    ext τ
    simp only [mem_ofPred_eq, mem_Ioo, ENNReal.ofReal_lt_ofReal_iff hS]
  rw [he, Real.volume_Ioo, sub_zero]
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped ProbabilityTheory MatrixOrder
/-- The terminal evolution statement, including the full context. -/
def TerminalEvolutionConclusion : Prop :=
∀ (n : ℕ) (hn : 1 ≤ n)
    (lam Lam m L_b : ℝ)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ L_b)
    (Ω : Set (Vec n))
    (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n)
    (b : Vec n → Vec n)
    (hΩ : IsAdmissibleEvolutionDomain Ω)
    (hγ : IsContinuousPiecewiseC1 γ)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (hb_smooth : IsSmoothDrift b)
    (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
    (hb_coercive : HasUnitDirectionDriftCoercivity m b),
    let _ := hn
    let _ := hlam
    let _ := hlamLam
    let _ := hm
    let _ := hmLb
    let _ := hγ
    let _ := hB_smooth
    let _ := hB_symm
    let _ := hB_ell
    let _ := hb_smooth
    let _ := hb_lipschitz
    let _ := hb_coercive
    ∃ P : TerminalOperatorFamily Ω γ,
      ∃ K : MovingFiberKernel Ω γ,
        (∀ (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)),
          IsSmoothCompactTerminalDatum Ω γ τ F →
            ∃ u : KineticPoint n → ℝ,
              IsClassicalTerminalSolution Ω γ B b τ F u ∧
              (∀ (σ : ℝ) (hστ : σ ≤ τ)
                  (p : EvolutionState Ω γ σ),
                u ⟨σ, p.1.1, p.1.2⟩ =
                  P σ τ hστ (terminalStateDatum F) p) ∧
              (∀ v : KineticPoint n → ℝ,
                IsClassicalTerminalSolution Ω γ B b τ F v →
                  EqOn v u (evolutionPastClosedCylinder Ω γ τ))) ∧
        (∀ (σ : ℝ),
          P σ σ le_rfl =
            (LinearMap.id :
              BoundedBorel (EvolutionState Ω γ σ) →ₗ[ℝ]
                BoundedBorel (EvolutionState Ω γ σ))) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
            (f : BoundedBorel (EvolutionState Ω γ τ)),
          0 ≤ f → 0 ≤ P σ τ hστ f) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ),
          P σ τ hστ (1 : BoundedBorel (EvolutionState Ω γ τ)) ≤
            (1 : BoundedBorel (EvolutionState Ω γ σ))) ∧
        (∀ (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ),
          P σ τ (hσr.trans hrτ) =
            (P σ r hσr).comp (P r τ hrτ)) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
            (p : EvolutionState Ω γ σ)
            (f : BoundedBorel (EvolutionState Ω γ τ)),
          P σ τ hστ f p =
            ∫ q, f q ∂(K.fiberKernel
              (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
              σ τ hστ p)) ∧
        (∀ q : EvolutionQuery Ω γ,
          (K.master q).restrict (evolutionStateSet Ω γ q.1.2.1) =
            K.master q) ∧
        (∀ q : EvolutionQuery Ω γ, K.master q univ ≤ 1) ∧
        (∀ (E : Set (EvolutionAmbientState n))
            (hE : MeasurableSet E),
          let _ := hE
          Measurable (fun q : EvolutionQuery Ω γ => K.master q E)) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
            (p : EvolutionState Ω γ σ),
          K.fiberKernel
            (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
            σ τ hστ p univ ≤ 1) ∧
        MovingFiberKernel.HasEndpoint K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) ∧
        MovingFiberKernel.HasComposition K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) ∧
        (∀ (hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z'),
          let _ := hBz
          IsTranslationCovariantEvolution Ω γ
            (measurableSet_of_isAdmissibleEvolutionDomain hΩ) K) ∧
        IsDomainMonotoneEvolution Ω γ B b K ∧
        HasParabolicMarginalBundle Ω γ
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B K
end

section
open scoped ENNReal ProbabilityTheory
/-- Displacement Fourier phase, with terminal states ordered (v,z). -/
def fourierPhase (ξ z : Vec d) (q : EvolutionAmbientState d) : ℂ :=
  Complex.exp (-Complex.I * (vecDot ξ (q.2 - z) : ℂ))

/-- Exact source characterization of the Fourier-projected complex measure. -/
def IsFourierProjection {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) (ξ : Vec d)
    (ν : ComplexMeasure (Vec d)) : Prop :=
  ∀ E : Set (Vec d), MeasurableSet E →
    ν E = ∫ w in E ×ˢ univ, fourierPhase ξ q.1.2.2.2 w ∂K.master q

/-- The phase has modulus one. -/
theorem norm_fourierPhase (ξ z : Vec d) (q : EvolutionAmbientState d) :
    ‖fourierPhase ξ z q‖ = 1 := by
  simp [fourierPhase, Complex.norm_exp, Complex.mul_re]

/-- The phase is continuous. -/
theorem continuous_fourierPhase {d : ℕ} (ξ z : Vec d) :
    Continuous (fourierPhase ξ z) := by
  unfold fourierPhase vecDot
  fun_prop

/-- Master measures are finite by their sub-Markov bound. -/
instance master_isFiniteMeasure {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) : IsFiniteMeasure (K.master q) :=
  ⟨(K.mass_le_one q).trans_lt ENNReal.one_lt_top⟩

/-- Modulus-one phases are integrable without additional hypotheses. -/
theorem fourierPhase_integrable {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) (ξ z : Vec d) :
    Integrable (fourierPhase ξ z) (K.master q) := by
  exact Integrable.mono' (integrable_const (1 : ℝ))
    (continuous_fourierPhase ξ z).measurable.aestronglyMeasurable
    (Eventually.of_forall (fun w => (norm_fourierPhase ξ z w).le))

/-- The concrete density pushforward has the source characterization. -/
theorem densityMap_isFourierProjection {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ)
    (ξ : Vec d) : IsFourierProjection K q ξ
      (((K.master q).withDensityᵥ (fourierPhase ξ q.1.2.2.2)).map Prod.fst) := by
  intro E hE
  rw [VectorMeasure.map_apply _ measurable_fst hE,
    withDensityᵥ_apply (fourierPhase_integrable K q ξ _) (measurable_fst hE)]
  have hset : (Prod.fst : EvolutionAmbientState d → Vec d) ⁻¹' E = E ×ˢ univ := by
    ext w
    simp
  rw [hset]

/-- Well-definedness must be proved before materializing the Fourier measure. -/
theorem existsUnique_fourierProjection {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (q : EvolutionQuery Ω γ) (ξ : Vec d) :
    ∃! ν : ComplexMeasure (Vec d), IsFourierProjection K q ξ ν := by
  refine ⟨_, densityMap_isFourierProjection K q ξ, ?_⟩
  intro ν hν
  apply VectorMeasure.ext
  intro E hE
  exact (hν E hE).trans ((densityMap_isFourierProjection K q ξ E hE).symm)


/-- Fourier measure selected only after existence and uniqueness are proved. -/
def fourierProjection {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) (ξ : Vec d) :
    ComplexMeasure (Vec d) := (existsUnique_fourierProjection K q ξ).exists.choose

/-- The full characterization accompanies the unique-choice definition. -/
theorem fourierProjection_spec {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) (ξ : Vec d) :
    IsFourierProjection K q ξ (fourierProjection K q ξ) :=
  (existsUnique_fourierProjection K q ξ).exists.choose_spec

/-- Any characterized measure equals the integrable density pushforward. -/
theorem fourierProjection_eq_densityMap {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ)
    (ξ : Vec d) (ν : ComplexMeasure (Vec d)) (hν : IsFourierProjection K q ξ ν) :
    ν = ((K.master q).withDensityᵥ (fourierPhase ξ q.1.2.2.2)).map Prod.fst := by
  apply VectorMeasure.ext
  intro E hE
  exact (hν E hE).trans ((densityMap_isFourierProjection K q ξ E hE).symm)
end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
