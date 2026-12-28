module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.MeasurableOfIntegralMeasurable
public import HypoellipticAleksandrov.Evolution.MeasurableMeasureFamilyOfSmoothTests
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.Evolution.TerminalKernelDomainDominationOfMasterEq
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Floor.Semiring
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Probability.Kernel.Composition.Prod
public import HypoellipticAleksandrov.Holder.CovarianceDet
public import HypoellipticAleksandrov.Evolution.GaussianProfilePositionDeriv

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology MatrixOrder ENNReal ProbabilityTheory NNReal

namespace KineticAleksandrovChallenge

/-- Assemble every conjunct using one operator and one master-kernel witness.
The premises are the composition identity and the joint measurability of the master kernel;
the marginal package is consumed directly. -/
theorem exists_terminalEvolution {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) :
    ∃ P : TerminalOperatorFamily Ω γ,
      ∃ K ,
        (∀ τ F,
          IsSmoothCompactTerminalDatum Ω γ τ F →
            ∃ u ,
              IsClassicalTerminalSolution Ω γ B b τ F u ∧
              (∀ σ hστ
                  p,
                u ⟨σ, p.1.1, p.1.2⟩ =
                  P σ τ hστ (terminalStateDatum F) p) ∧
              (∀ v ,
                IsClassicalTerminalSolution Ω γ B b τ F v →
                  EqOn v u (evolutionPastClosedCylinder Ω γ τ))) ∧
        (∀ σ,
          P σ σ le_rfl =
            LinearMap.id) ∧
        (∀ σ τ hστ
            f,
          0 ≤ f → 0 ≤ P σ τ hστ f) ∧
        (∀ σ τ hστ,
          P σ τ hστ 1 ≤
            1) ∧
        (∀ σ r τ hσr hrτ,
          P σ τ (hσr.trans hrτ) =
            (P σ r hσr).comp (P r τ hrτ)) ∧
        (∀ σ τ hστ
            p
            f,
          P σ τ hστ f p =
            ∫ q, f q ∂(K.fiberKernel
              (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ)
              σ τ hστ p)) ∧
        (∀ q ,
          (K.master q).restrict (evolutionStateSet Ω γ q.1.2.1) =
            K.master q) ∧
        (∀ q , K.master q Set.univ ≤ 1) ∧
        (∀ E
            (hE : MeasurableSet E),
          let _ := hE
          Measurable (fun q => K.master q E)) ∧
        (∀ σ τ hστ
            p,
          K.fiberKernel
            (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ)
            σ τ hστ p Set.univ ≤ 1) ∧
        MovingFiberKernel.HasEndpoint K
          (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) ∧
        MovingFiberKernel.HasComposition K
          (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) ∧
        (∀ (hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z'),
          let _ := hBz
          IsTranslationCovariantEvolution Ω γ
            (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) K) ∧
        IsDomainMonotoneEvolution Ω γ B b K ∧
        HasParabolicMarginalBundle Ω γ
          (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) B K
 := by
  have hComp := terminalOperators_comp hev
  have hKComp := terminalFiberKernel_comp hev
  have hJoint := measurable_terminalMeasure hev
  let K := constructionTerminalKernel hev hJoint
  have hK (q : EvolutionQuery Ω γ) : K.master q = terminalMeasure hev q := rfl
  have hFiber (σ τ : ℝ) (hστ : σ ≤ τ) :=
    constructionTerminalKernel_fiber_eq hev hJoint σ τ hστ
  have hComposition : K.HasComposition
      (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) := by
    assumption
  have hBasic := terminalOperators_basic hev
  refine ⟨terminalOperators hev, K, ?_, hBasic.1, hBasic.2.1, hBasic.2.2.1, ?_, ?_,
    K.terminal_support, K.mass_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact terminalOperators_classical hev
  · assumption
  · intro σ τ hστ p f
    rw [hFiber]
    exact terminalOperators_apply hev σ τ hστ f p
  · exact K.jointlyMeasurable_apply
  · exact K.fiberKernel_mass_le_one (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ)
  · intro σ
    rw [hFiber]
    exact hBasic.2.2.2 σ
  · assumption
  · exact terminalKernel_translation_of_master_eq hev K hK
  · exact terminalKernel_domain_domination_of_master_eq hev K hK
  · exact terminalMarginal_properties_of_master_eq hev K hK hComposition

/-- The premise of Theorem A follows by whole-space identity-drift specialization. -/
theorem taAssemblyEvolution_of_conclusion
    (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∀ B , IsSectionTwoCoefficient lam Lam B →
      ∃ (S : TerminalOperatorFamily (wholeSpace d) (fun _ => 0))
        (K : MovingFiberKernel (wholeSpace d) (fun _ => 0)),
        RealizesTerminalEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ
          (zIndependentCoefficient B) (identityDrift d) S K ∧
        (∀ (hBz : ∀ (σ : ℝ) (y z z' : Vec d),
          (zIndependentCoefficient B) σ y z = (zIndependentCoefficient B) σ y z'),
          let _ := hBz
          IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0)
            MeasurableSet.univ K) ∧
        IsDomainMonotoneEvolution (wholeSpace d) (fun _ => 0)
          (zIndependentCoefficient B) (identityDrift d) K ∧
        HasParabolicMarginalBundle (wholeSpace d) (fun _ => 0)
          MeasurableSet.univ (zIndependentCoefficient B) K := by
  intro B hB
  obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  have hb := identityDrift_bounds d
  obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, hcov, hmono, hpar⟩ :=
    exists_terminalEvolution ⟨hd, hlam, hlamLam, one_pos, le_rfl, wholeSpace_admissible d, zeroCurve_piecewiseC1 d, hBs, hBsym, hBell, identityDrift_smooth d, hb.1, hb.2⟩
  exact ⟨S, K, ⟨hc, hi, he, hcomp⟩, hcov, hmono, hpar⟩

/-- Displacement Fourier phase, with terminal states ordered (v,z). -/
def fourierPhase {d : ℕ} (ξ z : Vec d) (q : EvolutionAmbientState d) : ℂ :=
  Complex.exp (-Complex.I * (vecDot ξ (q.2 - z)))

/-- Exact source characterization of the Fourier-projected complex measure. -/
def IsFourierProjection {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) (ξ : Vec d)
    (ν : ComplexMeasure (Vec d)) : Prop :=
  ∀ E , MeasurableSet E →
    ν E = ∫ w in E ×ˢ Set.univ, fourierPhase ξ q.1.2.2.2 w ∂K.master q

/-- Literal Section 3 notation: `TV`. -/
abbrev TV {d : ℕ} (ν : ComplexMeasure (Vec d)) : ℝ :=
  (ν.variation univ).toReal

/-- Total variation on the whole carrier, before any conversion to real. -/
abbrev totalVariationNorm {d : ℕ} (ν : ComplexMeasure (Vec d)) : ℝ≥0∞ :=
  ν.variation Set.univ

/-- The phase has modulus one. -/
theorem norm_fourierPhase {d : ℕ} (ξ z : Vec d) (q : EvolutionAmbientState d) :
    ‖fourierPhase ξ z q‖ = 1 := by
  simp [fourierPhase, Complex.norm_exp]

/-- The phase is continuous. -/
theorem continuous_fourierPhase {d : ℕ} (ξ z : Vec d) :
    Continuous (fourierPhase ξ z) := by
  unfold fourierPhase vecDot
  fun_prop

/-- Modulus-one phases are integrable without additional hypotheses. -/
theorem fourierPhase_integrable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) (ξ z : Vec d) :
    Integrable (fourierPhase ξ z) (K.master q) := Integrable.mono' (integrable_const 1)
    (continuous_fourierPhase ξ z).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun w => (norm_fourierPhase ξ z w).le))

/-- The concrete density pushforward has the source characterization. -/
theorem densityMap_isFourierProjection {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ)
    (ξ : Vec d) : IsFourierProjection K q ξ
      (((K.master q).withDensityᵥ (fourierPhase ξ q.1.2.2.2)).map Prod.fst) := by
  intro E hE
  rw [VectorMeasure.map_apply _ measurable_fst hE,
    withDensityᵥ_apply (fourierPhase_integrable K q ξ _) (measurable_fst hE)]
  have hset : (Prod.fst : EvolutionAmbientState d → Vec d) ⁻¹' E = E ×ˢ univ := by
    grind
  grind

/-- Well-definedness must be proved before materializing the Fourier measure. -/
theorem existsUnique_fourierProjection {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (q : EvolutionQuery Ω γ) (ξ : Vec d) :
    ∃! ν , IsFourierProjection K q ξ ν := by
  refine ⟨_, densityMap_isFourierProjection K q ξ, ?_⟩
  intro ν hν
  apply VectorMeasure.ext
  intro E hE
  exact (hν E hE).trans ((densityMap_isFourierProjection K q ξ E hE).symm)

/-- Fourier measure selected only after existence and uniqueness are proved. -/
def fourierProjection {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) (ξ : Vec d) :
    ComplexMeasure (Vec d) := (existsUnique_fourierProjection K q ξ).exists.choose

/-- Whole-space Fourier kernels use starting position zero, removed later by covariance. -/
def fourierKernel {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec d) : ComplexMeasure (Vec d) :=
  fourierProjection K (wholeSpaceQuery σ τ hστ v 0) ξ

/-- The full characterization accompanies the unique-choice definition. -/
theorem fourierProjection_spec {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) (ξ : Vec d) :
    IsFourierProjection K q ξ (fourierProjection K q ξ) :=
  (existsUnique_fourierProjection K q ξ).exists.choose_spec

/-- The whole-space Fourier kernel satisfies the displacement integral characterization. -/
theorem fourierKernel_spec {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec d) :
    IsFourierProjection K (wholeSpaceQuery σ τ hστ v 0) ξ
      (fourierKernel K σ τ hστ ξ v) :=
  fourierProjection_spec K _ ξ

/-- Any characterized measure equals the integrable density pushforward. -/
theorem fourierProjection_eq_densityMap {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ)
    (ξ : Vec d) (ν : ComplexMeasure (Vec d)) (hν : IsFourierProjection K q ξ ν) :
    ν = ((K.master q).withDensityᵥ (fourierPhase ξ q.1.2.2.2)).map Prod.fst := by
  apply VectorMeasure.ext
  intro E hE
  exact (hν E hE).trans ((densityMap_isFourierProjection K q ξ E hE).symm)

/-- Variation is dominated by the source velocity marginal. -/
theorem fourierProjection_variation_le {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (q : EvolutionQuery Ω γ) (ξ : Vec d)
    (ν : ComplexMeasure (Vec d)) (hν : IsFourierProjection K q ξ ν) :
    ν.variation ≤ K.firstMarginal q := by
  rw [fourierProjection_eq_densityMap K q ξ ν hν]
  calc
    _ ≤ (((K.master q).withDensityᵥ (fourierPhase ξ q.1.2.2.2)).variation).map Prod.fst :=
      VectorMeasure.variation_map_le
    _ = (K.master q).map Prod.fst := by
      rw [Measure.variation_withDensityᵥ (fourierPhase_integrable K q ξ _)]
      have hphase : (fun w => ‖fourierPhase ξ q.1.2.2.2 w‖ₑ) = 1 := by
        funext w
        rw [← ofReal_norm, norm_fourierPhase]
        norm_num
      simp_all
    _ = K.firstMarginal q := by
      rfl

/-- The projected measure has total variation at most one. -/
theorem fourierProjection_totalVariation_le_one {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (q : EvolutionQuery Ω γ) (ξ : Vec d)
    (ν : ComplexMeasure (Vec d)) (hν : IsFourierProjection K q ξ ν) :
    totalVariationNorm ν ≤ 1 := by
  apply (Measure.le_iff.1 (fourierProjection_variation_le K q ξ ν hν) univ
    MeasurableSet.univ).trans
  rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
    Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  exact K.mass_le_one q

/-- Sub-Markov contraction bounds the Fourier kernel's total variation by one. -/
theorem fourierKernel_totalVariation_le_one {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec d) :
    totalVariationNorm (fourierKernel K σ τ hστ ξ v) ≤ 1 :=
  fourierProjection_totalVariation_le_one K _ ξ _ (fourierKernel_spec K σ τ hστ ξ v)

/-- The exponent `β_γ = (d+2)/(2γ) - d/2` of Proposition Proposition 4.2. -/
def slabBeta (d : ℕ) (γ : ℝ) : ℝ := (d + 2) / (2 * γ) - d / 2

/-- The upper Lebesgue exponent `γ₀ = (d+1)/d`. -/
def slabGamma0 (d : ℕ) : ℝ := (d + 1) / d

/-- Occupation and Fourier height bounds on the slab `(T, 2T)`, with exponential rate `c` in time. -/
def SlabFourierBounds (d : ℕ) (C : ℝ → ℝ≥0) (c : ℝ) (M : ℝ≥0∞) (T : ℝ)
    (Γ : Measure (GreenCarrier d)) : Prop :=
  (∃ g , Measurable g ∧
      (∀ E : Set (SlabBase d), MeasurableSet E →
        Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} =
          ∫⁻ y in E, g y ∂slabBase d T) ∧
      ∀ γ , 1 ≤ γ → γ ≤ slabGamma0 d →
        eLpNorm g (ENNReal.ofReal γ) (slabBase d T) ≤
          (C γ) * M * ENNReal.ofReal (T ^ slabBeta d γ)) ∧
  ∃ k : Vec d → SlabBase d → ℂ,
      (∀ ξ, Integrable (k ξ) (slabBase d T) ∧
        ∀ E , MeasurableSet E →
          ∫ y in E, k ξ y ∂slabBase d T =
            ∫ p in {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
              Complex.exp (-((vecDot ξ p.2.2) * Complex.I)) ∂Γ) ∧
      ∀ γ , 1 ≤ γ → γ ≤ slabGamma0 d →
        ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
            ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
          (C γ) * M * ENNReal.ofReal (T ^ (slabBeta d γ - 3 * d / 2) * Real.exp (-c * T))

/-- The decay estimate (3.1) with constants `C, c` for the kernel `K`. -/
def FourierDecayBoundedBy {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0)) (C c : ℝ) : Prop :=
  ∀ (σ τ : ℝ) (h : σ < τ) v ξ,
    totalVariationNorm (fourierKernel K σ τ h.le ξ v) ≤
      ENNReal.ofReal (C * Real.exp (-(c * (τ - σ) * vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))))

/-- `g` is a non-negative Borel density on `(0,S) × ℝ^d` of the occupation measure of `ρ`
(companion paper, (4.2)), tested against all bounded Borel `φ`. -/
def SlabOccupationDensity {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (σ₀ S : ℝ) (ρ : Measure (Vec d)) (g : ℝ × Vec d → ℝ) : Prop :=
  Measurable g ∧ (∀ q, 0 ≤ g q) ∧
    ∀ φ : BoundedBorel (ℝ × Vec d),
      (∫ q, φ q * g q ∂volume.restrict (Ioo 0 S ×ˢ univ)) =
        ∫ v, ∫ τ , ∫ w, φ (τ.1, w)
            ∂K.firstMarginal (wholeSpaceQuery σ₀ (σ₀ + τ.1)
              (le_add_of_nonneg_right τ.2.1.le) v 0)
          ∂elapsedVolume (ENNReal.ofReal S) ∂ρ

/-- The occupation estimate of Proposition 4.2 with constants `C` (whole-space case, kernel `K`):
nonnegative constants for `1 ≤ γ ≤ γ₀`, and for every finite `ρ`, start time and horizon an
occupation density with `‖g‖_{L^γ} ≤ C_γ M S^{β_γ}`. -/
def OccupationBoundedBy {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0)) (C : ℝ → ℝ) : Prop :=
  (∀ γ , 1 ≤ γ → γ ≤ slabGamma0 d → 0 ≤ C γ) ∧
    ∀ ρ [IsFiniteMeasure ρ] σ₀ S, 0 < S →
      ∃ g , SlabOccupationDensity K σ₀ S ρ g ∧
        ∀ γ , 1 ≤ γ → γ ≤ slabGamma0 d →
          MemLp g (ENNReal.ofReal γ) (volume.restrict (Ioo 0 S ×ˢ univ)) ∧
          (eLpNorm g (ENNReal.ofReal γ)
              (volume.restrict (Ioo 0 S ×ˢ univ))).toReal ≤
            C γ * (ρ univ).toReal * S ^ slabBeta d γ

/-- Family form of the conclusion of Proposition 4.2 (case W): the structural constants `C_γ`
depend on `d, λ, Λ` only and serve every coefficient with bounds `λ, Λ` and every realizing
evolution `(S, K)`. -/
def ParabolicOccupationFamily (d : ℕ) (lam Lam : ℝ) : Prop :=
  ∃ C , ∀ B , IsSectionTwoCoefficient lam Lam B →
    ∀ S
      K,
      RealizesTerminalEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ
        (zIndependentCoefficient B) (identityDrift d) S K → OccupationBoundedBy K C

/-- Family form of the conclusion of Proposition 3.1 (case W, (3.1)): constants `C, c > 0`
depend on `d, λ, Λ` only. -/
def FourierDecayFamily (d : ℕ) (lam Lam : ℝ) : Prop :=
  ∃ C c , 0 < C ∧ 0 < c ∧ ∀ B , IsSectionTwoCoefficient lam Lam B →
    ∀ S
      K,
      RealizesTerminalEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ
        (zIndependentCoefficient B) (identityDrift d) S K → FourierDecayBoundedBy K C c

/-- Block constants produce a prefactor at least one and a positive decay rate. -/
theorem decay_constants {δ L : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hL : 0 < L) :
    1 ≤ (1 - δ)⁻¹ ∧ 0 < -Real.log (1 - δ) / L := by
  have ha : 0 < 1 - δ := sub_pos.mpr hδ1
  constructor
  · exact (one_le_inv₀ ha).mpr (by linarith only [hδ])
  · exact div_pos (neg_pos.mpr (Real.log_neg ha (by linarith only [hδ]))) hL

/-- A characterized Fourier measure at a whole-space query is the canonical Fourier kernel. -/
theorem iteration_projection_eq {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) stationary) (σ τ : ℝ) (hστ : σ ≤ τ)
    (v ξ : Vec d) (q : EvolutionQuery (wholeSpace d) stationary)
    (hq : q.1 = (σ, τ, v, 0)) (ν : ComplexMeasure (Vec d))
    (hν : IsFourierProjection K q ξ ν) : ν = fourierKernel K σ τ hστ ξ v := by
  have he : q = wholeSpaceQuery σ τ hστ v 0 := Subtype.ext hq
  subst q
  apply VectorMeasure.ext
  intro E hE
  exact (hν E hE).trans ((fourierKernel_spec K σ τ hστ ξ v E hE).symm)

/-- Smooth cutoffs detect domination of finite measures on open sets. -/
theorem measure_open_le_of_smooth_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {U : Set E}
    (h : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν)
    {V : Set E} (hV : IsOpen V) (hVU : V ⊆ U) : μ V ≤ ν V := by
  refine le_of_forall_lt fun r hr => ?_
  obtain ⟨C, hCV, hCc, hrC⟩ := hV.exists_lt_isCompact hr
  obtain ⟨φ, hφ, hφc, hφV, hφr, hφ1⟩ := exists_smooth_cutoff hCc hV hCV
  have hint (m : Measure E) [IsFiniteMeasure m] :
      ENNReal.ofReal (∫ x, φ x ∂m) = ∫⁻ x, ENNReal.ofReal (φ x) ∂m :=
    ofReal_integral_eq_lintegral_ofReal (hφ.continuous.integrable_of_hasCompactSupport hφc)
      (Eventually.of_forall fun x => (hφr x).1)
  have hm := ENNReal.ofReal_le_ofReal (h φ hφ hφc (hφV.trans hVU) hφr)
  rw [hint, hint] at hm
  refine hrC.trans_le (le_trans ?_ (hm.trans ?_))
  · rw [← lintegral_indicator_one hCc.measurableSet]
    exact lintegral_mono fun x => by by_cases hx : x ∈ C <;> simp [hx, hφ1]
  · rw [← lintegral_indicator_one hV.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ V
    · simpa [hx] using (hφr x).2
    · simp [hx, image_eq_zero_of_notMem_tsupport fun hh => hx (hφV hh)]

/-- Finite measures vanishing off an open set `U` are determined by smooth compact tests in `U`. -/
theorem measure_eq_of_smooth_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {U : Set E} (hU : IsOpen U) (hμ : μ Uᶜ = 0) (hν : ν Uᶜ = 0)
    (h : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) :
    μ = ν := by
  have hopen : ∀ {m : Measure E}, m Uᶜ = 0 → ∀ O , m O = m (O ∩ U) := by
    intro m hm O
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc m O ≤ m ((O ∩ U) ∪ Uᶜ) := measure_mono (fun x hx => by
          grind)
      _ ≤ _ := measure_union_le _ _
      _ = m (O ∩ U) := by rw [hm, add_zero]
  have key : ∀ O , IsOpen O → μ O = ν O := by
    intro O hO
    rw [hopen hν]
    rw [hopen hμ]
    have hOU := hO.inter hU
    exact le_antisymm (measure_open_le_of_smooth_le (fun φ h1 h2 h3 h4 => (h φ h1 h2 h3 h4).le) hOU inter_subset_right)
      (measure_open_le_of_smooth_le (fun φ h1 h2 h3 h4 => (h φ h1 h2 h3 h4).ge) hOU inter_subset_right)
  exact ext_of_generate_finite {s | IsOpen s} (BorelSpace.measurable_eq)
    isPiSystem_isOpen (fun O hO => key O hO) (key univ isOpen_univ)

/-- A smooth `[0,1]`-valued function, viewed as a bounded Borel datum. -/
def smoothTestDatum {d : ℕ} (φ : EvolutionAmbientState d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hr : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) : BoundedBorel (EvolutionAmbientState d) :=
  ⟨φ, hφ.continuous.measurable, 1, zero_le_one, fun x => by
    rw [abs_of_nonneg (hr x).1]; exact (hr x).2⟩

/-- The ambient master integral of a measurable function is the fiber integral of its
restriction. -/
theorem integral_master_eq_fiber {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) (F : EvolutionAmbientState d → ℝ)
    (hF : Measurable F) :
    ∫ x, F x ∂K.master (evolutionQueryOfState Ω γ σ τ hστ p) =
      ∫ q, F q.1 ∂K.fiberKernel hΩ σ τ hστ p := by
  rw [← K.map_fiberKernel_eq_master hΩ σ τ hστ p,
    integral_map measurable_subtype_coe.aemeasurable hF.aestronglyMeasurable]

/-- Any realization of the terminal evolution consists of the terminal measures. -/
theorem realizes_master_eq_terminalMeasure {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    {S : TerminalOperatorFamily Ω γ} {K : MovingFiberKernel Ω γ}
    (hreal : RealizesTerminalEvolution Ω γ (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) B b S K)
    (q : EvolutionQuery Ω γ) : K.master q = terminalMeasure hev q :=
  terminalMeasure_eq_of_spec hev q _ (K.mass_le_one q) (K.terminal_support q) fun F hF => by
    obtain ⟨u, hu, hr, -⟩ := hreal.1 q.1.2.1 F hF
    rw [terminalValue_eq_of_solution hev _ _ _ _ F hF u hu, hr _ q.2.1, hreal.2.1]
    exact integral_master_eq_fiber K _ _ _ q.2.1 ⟨q.1.2.2, q.2.2⟩ F F.measurable

/-- Two realizations give the same operator value on every smooth compact datum. -/
theorem realizes_fiber_integral_eq {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} {B : FullKineticCoefficient d} {b : Vec d → Vec d}
    {S S' : TerminalOperatorFamily Ω γ} {K K' : MovingFiberKernel Ω γ}
    (hΩ : MeasurableSet Ω)
    (h : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (h' : RealizesTerminalEvolution Ω γ hΩ B b S' K')
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState d)) (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∫ q, F q.1 ∂K.fiberKernel hΩ σ τ hστ p = ∫ q, F q.1 ∂K'.fiberKernel hΩ σ τ hστ p := by
  obtain ⟨u, hu, hup, huniq⟩ := h.1 τ F hF
  obtain ⟨u', hu', hup', -⟩ := h'.1 τ F hF
  have hmem : (⟨σ, p.1.1, p.1.2⟩ : KineticPoint d) ∈ evolutionPastClosedCylinder Ω γ τ :=
    ⟨hστ, subset_closure p.2.1⟩
  have hEq := huniq u' hu' hmem
  calc ∫ q, F q.1 ∂K.fiberKernel hΩ σ τ hστ p
      = S σ τ hστ (terminalStateDatum F) p := (h.2.1 σ τ hστ p (terminalStateDatum F)).symm
    _ = _ := (hup σ hστ p).symm
    _ = _ := hEq.symm
    _ = _ := hup' σ hστ p
    _ = _ := h'.2.1 σ τ hστ p (terminalStateDatum F)

/-- Master kernels of two realizations of the same data agree. -/
theorem realizes_master_eq {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} {B : FullKineticCoefficient d} {b : Vec d → Vec d}
    {S S' : TerminalOperatorFamily Ω γ} {K K' : MovingFiberKernel Ω γ}
    (hΩo : IsOpen Ω)
    (h : RealizesTerminalEvolution Ω γ hΩo.measurableSet B b S K)
    (h' : RealizesTerminalEvolution Ω γ hΩo.measurableSet B b S' K') :
    K.master = K'.master := by
  ext q : 1
  have hU : IsOpen (evolutionStateSet Ω γ q.1.2.1) :=
    (isOpen_movingDomain hΩo _).prod isOpen_univ
  have hq : evolutionQueryOfState Ω γ q.1.1 q.1.2.1 q.2.1 ⟨q.1.2.2, q.2.2⟩ = q := rfl
  have : ProbabilityTheory.IsFiniteKernel K.master := ⟨1, ENNReal.one_lt_top, fun q => by
    simpa using K.mass_le_one q⟩
  have : ProbabilityTheory.IsFiniteKernel K'.master := ⟨1, ENNReal.one_lt_top, fun q => by
    simpa using K'.mass_le_one q⟩
  have hz : ∀ m : Measure (EvolutionAmbientState d),
      m.restrict (evolutionStateSet Ω γ q.1.2.1) = m → m (evolutionStateSet Ω γ q.1.2.1)ᶜ = 0 := by
    intro m hm
    rw [← hm, Measure.restrict_apply hU.measurableSet.compl, compl_inter_self, measure_empty]
  refine measure_eq_of_smooth_integral_eq hU (hz _ (K.terminal_support q))
    (hz _ (K'.terminal_support q)) ?_
  intro φ hφ hφc hφU hφr
  have hF : IsSmoothCompactTerminalDatum Ω γ q.1.2.1 (smoothTestDatum φ hφ hφr) :=
    ⟨hφ, hφc, hφU⟩
  have key := realizes_fiber_integral_eq hΩo.measurableSet h h' q.1.1 q.1.2.1 q.2.1
    ⟨q.1.2.2, q.2.2⟩ _ hF
  rw [← hq]
  rw [integral_master_eq_fiber K hΩo.measurableSet _ _ _ _ φ hφ.continuous.measurable,
    integral_master_eq_fiber K' hΩo.measurableSet _ _ _ _ φ hφ.continuous.measurable]
  exact key

/-- Source uniqueness extends from compact smooth data to kernels and all Borel data. -/
theorem terminalEvolution_unique {d : ℕ} (Ω : Set (Vec d))
    (γ : ℝ → Vec d) (hΩ : IsAdmissibleEvolutionDomain Ω)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S S' : TerminalOperatorFamily Ω γ) (K K' : MovingFiberKernel Ω γ)
    (h : RealizesTerminalEvolution Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B b S K)
    (h' : RealizesTerminalEvolution Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B b S' K') :
    S = S' ∧ K = K' := by
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩ
  -- Terminal evolution for open base domain: the kernel is unique.
  have realizes_kernel_unique : K = K' := by
    obtain ⟨m', hs', hl'⟩ := K'
    cases (realizes_master_eq hΩo h h')
    rfl
  have hK := realizes_kernel_unique
  subst hK
  refine ⟨?_, rfl⟩
  funext σ τ hστ
  apply LinearMap.ext
  intro f
  apply BoundedBorel.ext
  intro p
  rw [h.2.1 σ τ hστ p f, h'.2.1 σ τ hστ p f]

/-- The authorized evolution premise supplies all structural clauses on the given kernel. -/
theorem iteration_evolution_clauses
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (S : TerminalOperatorFamily (wholeSpace d) stationary)
    (K : MovingFiberKernel (wholeSpace d) stationary)
    (hreal : RealizesTerminalEvolution (wholeSpace d) stationary MeasurableSet.univ
      (zIndependentCoefficient B) (identityDrift d) S K) :
    IsDomainMonotoneEvolution (wholeSpace d) stationary
      (zIndependentCoefficient B) (identityDrift d) K ∧
    HasParabolicMarginalBundle (wholeSpace d) stationary MeasurableSet.univ
      (zIndependentCoefficient B) K ∧
    IsTranslationCovariantEvolution (wholeSpace d) stationary MeasurableSet.univ K := by
  obtain ⟨hBs, hBy, hBell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  obtain ⟨P, K₀, hclass, hendpointP, hpos, hcontract, hcompP, hint,
    hsupp, hmass, hmeas, hfiber, hend, hcomp, hcov, hmono, hmargin⟩ :=
    exists_terminalEvolution ⟨hd, hlam, hlamLam, zero_lt_one, le_rfl, wholeSpace_admissible d, zeroCurve_piecewiseC1 d, hBs, hBy, hBell, identityDrift_smooth d, (identityDrift_bounds d).1, (identityDrift_bounds d).2⟩
  have hr₀ : RealizesTerminalEvolution (wholeSpace d) stationary MeasurableSet.univ
      (zIndependentCoefficient B) (identityDrift d) P K₀ :=
    ⟨hclass, hint, hend, hcomp⟩
  have hK := (terminalEvolution_unique (wholeSpace d) stationary (wholeSpace_admissible d)
    (zIndependentCoefficient B) (identityDrift d) S P K K₀ hreal hr₀).2
  subst K₀
  exact ⟨hmono, hmargin, hcov (fun _ _ _ _ => rfl)⟩

/-- Literal rescaled coefficient. -/
def scaledCoefficient {d : ℕ} (B : CoefficientField d) (σ₀ : ℝ)
    (v₀ : Vec d) (r : {r : ℝ // 0 < r}) : CoefficientField d :=
  fun τ Y => B (σ₀ + r.1 ^ 2 * τ) (v₀ + r.1 • Y)

/-- The stationary case W has the literal whole-space fiber. -/
theorem movingDomain_wholeSpace (d : ℕ) (σ : ℝ) :
    movingDomain (wholeSpace d) (fun _ => 0) σ = univ := by
  simp [movingDomain, wholeSpace]

/-- Affine coefficient rescaling preserves the original ellipticity constants. -/
theorem scaledCoefficient_sectionTwo {d : ℕ} (lam Lam : ℝ) (B : CoefficientField d)
    (hB : IsSectionTwoCoefficient lam Lam B) (σ₀ : ℝ) (v₀ : Vec d)
    (r : {r // 0 < r}) :
    IsSectionTwoCoefficient lam Lam (scaledCoefficient B σ₀ v₀ r) := by
  rcases hB with ⟨hpos, hle, hsmooth, hsymm, hlower, hupper⟩
  refine ⟨hpos, hle, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact (hsmooth i j).comp (by
      fun_prop : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Vec d × Vec d) =>
          (σ₀ + r.1 ^ 2 * q.1, (v₀ + r.1 • q.2.1, q.2.2))))
  · tauto
  · tauto
  tauto

/-- Literal Section 3 notation: `SourceCase`. -/
def SourceCase {d : ℕ} (D : Set (Vec d)) (b : Vec d → Vec d)
    (m Lb : ℝ) : Prop :=
  (D = univ ∧ b = id ∧ m = 1 ∧ Lb = 1) ∨
  (∃ hd : d = 1, ∃ a c , a < c ∧ hd ▸ D = oneDimensionalAxisBox a c)

/-- Literal Section 3 notation: `SourceSetting`. -/
def SourceSetting {d : ℕ} (lam Lam m Lb : ℝ) (D : Set (Vec d))
    (B : CoefficientField d) (b : Vec d → Vec d) : Prop :=
  IsSectionTwoCoefficient lam Lam B ∧ IsSmoothDrift b ∧
  0 < m ∧ m ≤ Lb ∧ HasTransportBounds m Lb b ∧ SourceCase D b m Lb

/-- A bounded Borel function is integrable against every finite measure. -/
theorem boundedBorel_integrable {α : Type*} [MeasurableSpace α]
    (f : BoundedBorel α) (μ : Measure α) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC, hbound⟩ := f.exists_bound
  exact Integrable.mono' (integrable_const C) f.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by simp_all))

/-- The terminal operator family obtained by integrating bounded Borel data against the
fibre kernels of `K`. -/
def fiberOperator {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) : TerminalOperatorFamily Ω γ :=
  fun σ τ hστ =>
    { toFun := fun f =>
        ⟨fun p => ∫ q, f q ∂K.fiberKernel hΩ σ τ hστ p,
          ⟨(StronglyMeasurable.integral_kernel
              f.measurable.stronglyMeasurable).measurable, by
            obtain ⟨C, hC, hb⟩ := f.exists_bound
            refine ⟨C, hC, fun p => ?_⟩
            have : IsFiniteMeasure (K.fiberKernel hΩ σ τ hστ p) :=
              ⟨(K.fiberKernel_mass_le_one hΩ σ τ hστ p).trans_lt ENNReal.one_lt_top⟩
            have h2 : (K.fiberKernel hΩ σ τ hστ p).real univ ≤ 1 := by
              rw [measureReal_def]
              simpa using ENNReal.toReal_mono ENNReal.one_ne_top
                (K.fiberKernel_mass_le_one hΩ σ τ hστ p)
            calc |∫ q, f q ∂K.fiberKernel hΩ σ τ hστ p|
                = ‖∫ q, f q ∂K.fiberKernel hΩ σ τ hστ p‖ := (Real.norm_eq_abs _).symm
              _ ≤ _ := (norm_integral_le_of_norm_le_const
                (Filter.Eventually.of_forall fun x => by
                simpa using hb x))
              _ ≤ C * 1 := by gcongr
              _ = C := mul_one C⟩⟩
      map_add' := by
        intro f g
        apply BoundedBorel.ext
        intro p
        have : IsFiniteMeasure (K.fiberKernel hΩ σ τ hστ p) :=
          ⟨(K.fiberKernel_mass_le_one hΩ σ τ hστ p).trans_lt ENNReal.one_lt_top⟩
        exact integral_add (boundedBorel_integrable f _) (boundedBorel_integrable g _)
      map_smul' := by
        intro c f
        apply BoundedBorel.ext
        intro p
        exact integral_smul c f }

/-- The whole space with the stationary curve is mapped to itself by every scaling. -/
theorem KineticAffineScaling.mapsDomain_wholeSpace {d : ℕ} (Φ : KineticAffineScaling d) :
    Φ.MapsDomain Set.univ (fun _ => 0) Set.univ (fun _ => 0) := by
  intro τ
  have h : ∀ σ : ℝ, movingDomain (Set.univ : Set (Vec d)) (fun _ => (0 : Vec d)) σ =
      Set.univ := movingDomain_wholeSpace d
  grind

/-- The source kinetic scaling `r ↦ (σ₀ + r² τ, v₀ + r Y, z₀ + (σ - σ₀) b(v₀) + r³ Z)`. -/
def KineticAffineScaling.ofRadius {d : ℕ} (σ₀ : ℝ) (v₀ z₀ : Vec d) (b : Vec d → Vec d)
    (r : {r : ℝ // 0 < r}) : KineticAffineScaling d where
  a := r.1 ^ 2
  c := r.1
  e := r.1 ^ 3
  σ₀ := σ₀
  y₀ := v₀
  z₀ := z₀
  w := b v₀
  a_pos := pow_pos r.2 2
  c_pos := r.2
  e_pos := pow_pos r.2 3

/-- Literal rescaled transport; source carrier includes only positive radii. -/
def scaledDrift {d : ℕ} (b : Vec d → Vec d) (v₀ : Vec d)
    (r : {r : ℝ // 0 < r}) : Vec d → Vec d :=
  fun Y => r.1⁻¹ • (b (v₀ + r.1 • Y) - b v₀)

/-- Positive dilation and transport subtraction preserve identity drift. -/
theorem scaledDrift_identity {d : ℕ} (v₀ : Vec d)
    (r : {r // 0 < r}) : scaledDrift (identityDrift d) v₀ r = identityDrift d := by
  funext Y
  simp [scaledDrift, identityDrift, smul_smul, inv_mul_cancel₀ (ne_of_gt r.2), one_smul]

/-- Hat time from original time. -/
def KineticAffineScaling.timeInv {d : ℕ} (Φ : KineticAffineScaling d) (σ : ℝ) : ℝ := (σ - Φ.σ₀) / Φ.a

/-- The inverse change of variables on kinetic points. -/
def KineticAffineScaling.pointInv {d : ℕ} (Φ : KineticAffineScaling d) (p : KineticPoint d) : KineticPoint d :=
  ⟨Φ.timeInv p.time, Φ.positionInv p.position,
    Φ.transportInv (Φ.timeInv p.time) p.velocity⟩

theorem KineticAffineScaling.MapsDomain.closure_eq {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (τ : ℝ) :
    closure (movingDomain Ω' γ' τ) = Φ.position ⁻¹' closure (movingDomain Ω γ (Φ.time τ)) := by
  rw [h τ]
  exact (Φ.positionHomeo.preimage_closure _).symm

theorem KineticAffineScaling.MapsDomain.mem_closedCylinder_iff {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (τ : ℝ) (p : KineticPoint d) :
    p ∈ evolutionPastClosedCylinder Ω' γ' τ ↔
      Φ.point p ∈ evolutionPastClosedCylinder Ω γ (Φ.time τ) := by
  simp [evolutionPastClosedCylinder, Φ.time_le_iff, h.closure_eq]

/-- Conjugate a kernel `κ : α' → β'` by measurable equivalences `e : α ≃ᵐ α'`, `f : β ≃ᵐ β'`:
`x ↦ (κ (e x)).map f.symm`. -/
def kernelConj {α β α' β' : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β'] (e : α ≃ᵐ α') (f : β ≃ᵐ β') (κ : Kernel α' β') : Kernel α β :=
  (κ.comap e e.measurable).map f.symm

theorem kernelConj_apply {α β α' β' : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace α'] [MeasurableSpace β'] (e : α ≃ᵐ α') (f : β ≃ᵐ β') (κ : Kernel α' β') (a : α) :
    kernelConj e f κ a = (κ (e a)).map f.symm := by
  rw [kernelConj, Kernel.map_apply _ f.symm.measurable, Kernel.comap_apply]

theorem kernelConj_id {α α' : Type*} [MeasurableSpace α] [MeasurableSpace α'] (e : α ≃ᵐ α') :
    kernelConj e e Kernel.id = Kernel.id := by
  ext a : 1
  rw [kernelConj_apply, Kernel.id_apply, Kernel.id_apply]
  exact (Measure.map_dirac' e.symm.measurable (e a)).trans (by simp)

theorem kernelConj_comp {α β γ α' β' γ' : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace γ'] (e : α ≃ᵐ α') (f : β ≃ᵐ β') (g : γ ≃ᵐ γ')
    (κ : Kernel α' β') (η : Kernel β' γ') :
    kernelConj e g (η ∘ₖ κ) = kernelConj f g η ∘ₖ kernelConj e f κ := by
  ext a S hS
  rw [kernelConj_apply, Kernel.comp_apply, Kernel.comp_apply, kernelConj_apply,
    Measure.map_apply g.symm.measurable hS,
    Measure.bind_apply (g.symm.measurable hS) η.measurable.aemeasurable,
    Measure.bind_apply hS (kernelConj f g η).measurable.aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hS) f.symm.measurable]
  refine lintegral_congr fun y => ?_
  rw [kernelConj_apply, f.apply_symm_apply, Measure.map_apply g.symm.measurable hS]

theorem KineticAffineScaling.timeInv_time {d : ℕ} (Φ : KineticAffineScaling d) (τ : ℝ) : Φ.timeInv (Φ.time τ) = τ := by
  unfold time timeInv
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ Φ.a_pos.ne']

theorem KineticAffineScaling.pointInv_point {d : ℕ} (Φ : KineticAffineScaling d) (p : KineticPoint d) : Φ.pointInv (Φ.point p) = p := by
  simp [pointInv, Φ.timeInv_time, Φ.positionInv_position,
    Φ.transportInv_transport]

/-- The change of variables on raw coordinates `(σ, (y, z))`. -/
def KineticAffineScaling.raw {d : ℕ} (Φ : KineticAffineScaling d) (q : ℝ × (Vec d × Vec d)) : ℝ × (Vec d × Vec d) :=
  (Φ.time q.1, (Φ.position q.2.1, Φ.transport q.1 q.2.2))

theorem vecDot_sub_left {d : ℕ} (x y z : Vec d) :
    vecDot (x - y) z = vecDot x z - vecDot y z := by
  simp [vecDot, sub_mul]

theorem vecDot_kineticVelocityGradient_eq_fderiv {d : ℕ} (u : KineticPoint d → ℝ) (p : KineticPoint d)
    (x : Vec d) :
    vecDot x (kineticVelocityGradient u p) =
      fderiv ℝ (fun v => u ⟨p.time, p.position, v⟩) p.velocity x := by
  rw [vecDot_comm]
  exact (fderiv_apply_eq_vecDot_classicalGradient _ _ _).symm

/-- The velocity gradient of `u ∘ Φ` scales by `e`, tested against any vector. -/
theorem KineticAffineScaling.vecDot_kineticVelocityGradient_comp_point {d : ℕ} (Φ : KineticAffineScaling d) {u : KineticPoint d → ℝ} {p : KineticPoint d}
    (hu : DifferentiableAt ℝ (rawLift u) (rawPoint (Φ.point p))) (x : Vec d) :
    vecDot x (kineticVelocityGradient (fun p => u (Φ.point p)) p) =
      Φ.e * vecDot x (kineticVelocityGradient u (Φ.point p)) := by
  have hT : HasFDerivAt (Φ.transport p.time)
      (Φ.e • ContinuousLinearMap.id ℝ (Vec d)) p.velocity := ((hasFDerivAt_id p.velocity).const_smul Φ.e).const_add _
  rw [vecDot_kineticVelocityGradient_eq_fderiv]
  have hfun : (fun v : Vec d => (fun p => u (Φ.point p)) ⟨p.time, p.position, v⟩) =
      (fun v : Vec d => u ⟨(Φ.point p).time, (Φ.point p).position, v⟩) ∘
        Φ.transport p.time := rfl
  rw [hfun, ((hasFDerivAt_velocitySlice hu).comp p.velocity hT).fderiv, vecDot_kineticVelocityGradient hu x]
  simp

/-- **Scaled operator** (companion paper, (2.11)): the transported forward operator of the
rescaled data on `u ∘ Φ` is `a` times the original operator on `u`, at every point where
`u` is `C²`. -/
theorem KineticAffineScaling.transportedForwardOperator_comp_point {d : ℕ} (Φ : KineticAffineScaling d) {u : KineticPoint d → ℝ} {p : KineticPoint d} (B : FullKineticCoefficient d)
    (b : Vec d → Vec d)
    (hu : ContDiffAt ℝ 2 (rawLift u) (rawPoint (Φ.point p))) :
    transportedForwardOperator (Φ.coefficient B) (Φ.drift b) (fun p => u (Φ.point p)) p =
      Φ.a * transportedForwardOperator B b u (Φ.point p) := by
  have hd :=
    hu.differentiableAt (by norm_num)
  have hlin : fderiv ℝ (rawLift u) (rawPoint (Φ.point p)) (Φ.a, (0, Φ.a • Φ.w)) =
      Φ.a * fderiv ℝ (rawLift u) (rawPoint (Φ.point p)) (1, (0, 0)) +
        Φ.a * fderiv ℝ (rawLift u) (rawPoint (Φ.point p)) (0, (0, Φ.w)) := by
    have : (Φ.a, (0, Φ.a • Φ.w)) =
        Φ.a • ((1, (0, 0)) : ℝ × (Vec d × Vec d)) +
          Φ.a • (0, (0, Φ.w)) := by
      simp
    rw [this, map_add, map_smul, map_smul]
    rfl
  -- The diffused Hessian of `u ∘ Φ` is `c²` times that of `u`.
  have diffusedHessian_comp_point : diffusedHessian (fun p => u (Φ.point p)) p = Φ.c ^ 2 • diffusedHessian u (Φ.point p) := by
    rw [diffusedHessian_eq_sliceHessian]
    have hg : ContDiffAt ℝ 2 (fun y => u ⟨(Φ.point p).time, y,
        (Φ.point p).velocity⟩) (Φ.y₀ + Φ.c • p.position) := by
      have hι : ContDiff ℝ (⊤) (fun y : Vec d => (Φ.time p.time, (y,
          Φ.transport p.time p.velocity))) := by
        fun_prop
      exact ContDiffAt.comp (g := rawLift u) (Φ.y₀ + Φ.c • p.position) hu
        (hι.contDiffAt.of_le (by norm_cast))
    exact sliceHessian_affine hg
  -- The time derivative of `u ∘ Φ`: `a (∂_σ u + w · ∇_z u)`, as a directional derivative.
  have kineticTimeDerivative_comp_point : kineticTimeDerivative (fun p => u (Φ.point p)) p =
        fderiv ℝ (rawLift u) (rawPoint (Φ.point p)) (Φ.a, (0, Φ.a • Φ.w)) := by
    have hid : HasDerivAt (fun r => Φ.a * r) Φ.a p.time := by
      simpa using HasDerivAt.const_mul Φ.a (hasDerivAt_id p.time)
    have h1 := hid.const_add Φ.σ₀
    have h2 : HasDerivAt (fun _ : ℝ => Φ.y₀ + Φ.c • p.position) 0 p.time :=
      hasDerivAt_const _ _
    have h23 := h2.prodMk (((HasDerivAt.smul_const hid Φ.w).const_add Φ.z₀).add_const (Φ.e • p.velocity))
    have hcurve : HasDerivAt (fun r : ℝ => Φ.raw (r, (p.position, p.velocity)))
        (Φ.a, (0, Φ.a • Φ.w)) p.time :=
      h1.prodMk h23
    exact (hd.hasFDerivAt.comp_hasDerivAt p.time hcurve).deriv
  rw [transportedForwardOperator_apply, transportedForwardOperator_apply,
    kineticTimeDerivative_comp_point, hlin, kineticTimeDerivative_eq_fderiv hd,
    diffusedHessian_comp_point]
  have hcoef : fullKineticCoefficientAt (Φ.coefficient B) p =
      (Φ.a / Φ.c ^ 2) • fullKineticCoefficientAt B (Φ.point p) := rfl
  rw [hcoef, matrixContraction_smul_left, matrixContraction_smul_right]
  have hdrift : Φ.drift b p.position =
      (Φ.a / Φ.e) • (b (Φ.point p).position - Φ.w) := rfl
  rw [hdrift, vecDot_smul_left, vecDot_sub_left,
    vecDot_kineticVelocityGradient_comp_point Φ hd,
    vecDot_kineticVelocityGradient_comp_point Φ hd, vecDot_kineticVelocityGradient hd Φ.w]
  have hc := Φ.c_pos.ne'
  have he := Φ.e_pos.ne'
  field_simp
  ring

/-- The raw interior cylinder of an open domain with continuous curve is open. -/
theorem KineticAffineScaling.isOpen_evolutionPastInteriorRaw {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (hΩ : IsOpen Ω) (hγ : Continuous γ) (τ : ℝ) :
    IsOpen (evolutionPastInteriorRaw Ω γ τ) := by
  have h : evolutionPastInteriorRaw Ω γ τ =
      {q | q.1 < τ} ∩
        (fun q => q.2.1 - γ q.1) ⁻¹' Ω := by
    ext q
    simp [evolutionPastInteriorRaw, mem_preimage,
      mem_movingDomain_iff]
  rw [h]
  refine (isOpen_lt continuous_fst continuous_const).inter (hΩ.preimage ?_)
  fun_prop

theorem KineticAffineScaling.time_lt_iff {d : ℕ} (Φ : KineticAffineScaling d) {x y : ℝ} : Φ.time x < Φ.time y ↔ x < y := by
  unfold time
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left (by linarith) Φ.a_pos.le
  · intro h
    nlinarith [Φ.a_pos]

theorem KineticAffineScaling.MapsDomain.mem_openCylinder_iff {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (τ : ℝ) (p : KineticPoint d) :
    p ∈ evolutionPastOpenCylinder Ω' γ' τ ↔
      Φ.point p ∈ evolutionPastOpenCylinder Ω γ (Φ.time τ) := by
  simp [evolutionPastOpenCylinder, Φ.time_lt_iff, h.mem_iff]

theorem KineticAffineScaling.time_inj {d : ℕ} (Φ : KineticAffineScaling d) {x y : ℝ} : Φ.time x = Φ.time y ↔ x = y := by
  constructor
  · intro h
    exact le_antisymm (Φ.time_le_iff.1 h.le) (Φ.time_le_iff.1 h.ge)
  grind

theorem KineticAffineScaling.MapsDomain.mem_terminalClosure_iff {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (τ : ℝ) (p : KineticPoint d) :
    p ∈ evolutionTerminalClosure Ω' γ' τ ↔
      Φ.point p ∈ evolutionTerminalClosure Ω γ (Φ.time τ) := by
  simp [evolutionTerminalClosure, Φ.time_inj, h.closure_eq]

theorem KineticAffineScaling.MapsDomain.frontier_eq {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (τ : ℝ) :
    frontier (movingDomain Ω' γ' τ) =
      Φ.position ⁻¹' frontier (movingDomain Ω γ (Φ.time τ)) := by
  rw [h τ]
  exact (Φ.positionHomeo.preimage_frontier _).symm

theorem KineticAffineScaling.MapsDomain.mem_lateralFrontier_iff {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (τ : ℝ) (p : KineticPoint d) :
    p ∈ evolutionLateralFrontier Ω' γ' τ ↔
      Φ.point p ∈ evolutionLateralFrontier Ω γ (Φ.time τ) := by
  simp [evolutionLateralFrontier, Φ.time_le_iff, h.frontier_eq]

theorem KineticAffineScaling.MapsDomain.mem_interiorRaw_iff {d : ℕ} {Φ : KineticAffineScaling d} {Ω Ω' : Set (Vec d)} {γ γ' : ℝ → Vec d} (h : Φ.MapsDomain Ω γ Ω' γ') (τ : ℝ) (q : ℝ × (Vec d × Vec d)) :
    q ∈ evolutionPastInteriorRaw Ω' γ' τ ↔
      Φ.raw q ∈ evolutionPastInteriorRaw Ω γ (Φ.time τ) := by
  simp [evolutionPastInteriorRaw, mem_ofPred_eq, raw, Φ.time_lt_iff, h.mem_iff]

theorem KineticAffineScaling.time_timeInv {d : ℕ} (Φ : KineticAffineScaling d) (σ : ℝ) : Φ.time (Φ.timeInv σ) = σ := by
  unfold time timeInv
  rw [mul_div_cancel₀ _ Φ.a_pos.ne']
  ring

theorem KineticAffineScaling.point_pointInv {d : ℕ} (Φ : KineticAffineScaling d) (p : KineticPoint d) : Φ.point (Φ.pointInv p) = p := by
  simp [point, pointInv, Φ.time_timeInv, Φ.position_positionInv,
    Φ.transport_transportInv]

end KineticAleksandrovChallenge
