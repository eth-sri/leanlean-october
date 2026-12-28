module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.TerminalKernelDomainDominationOfMasterEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Autonomous.BoundedConservationDatumSub
public import Mathlib.Tactic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecificLimits.Basic
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Field.GeomSum
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization
public import HypoellipticAleksandrov.Autonomous.VisitTimeQuadraticZeroOffWindow
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Autonomous.VelocityRawBandMeasurable
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Archimedean.Basic
public import HypoellipticAleksandrov.Evolution.GaussianProfilePositionDeriv
public import HypoellipticAleksandrov.Evolution.MeasurableMeasureFamilyOfSmoothTests
public import HypoellipticAleksandrov.Autonomous.EnlargedIsDensityOn
public import HypoellipticAleksandrov.Autonomous.FiniteUnionPointRestartPolesComponent
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral
public import HypoellipticAleksandrov.Bellman.BellmanAnnularTestCompact
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Maps.Proper.Basic
public import HypoellipticAleksandrov.Bellman.AutonomousOperatorAdd
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Connected.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Classical Topology ENNReal MatrixOrder BigOperators CompactlySupported NNReal

namespace KineticAleksandrovChallenge

/-- Every state is a terminal state of the full space. -/
theorem subset_fullspaceStates (τ : ℝ) (s : Set (EvolutionAmbientState 1)) :
    s ⊆ evolutionStateSet autonomousWholeDomain (fun _ => 0) τ := fun _ _ =>
  ⟨(movingDomain_wholeSpace 1 τ).symm ▸ mem_univ _, mem_univ _⟩

/-- Every bounded smooth datum has a classical solution represented by the supplied kernel. -/
theorem fullspace_bounded_smooth_solution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState 1)) (hF : ContDiff ℝ (⊤ : ℕ∞) F):
    ∃ u ,
      IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0)
        (evolutionCoefficient A.a) (identityDrift 1) τ F u ∧
      ∀ q , q.1.2.1 = τ →
        u ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩ = ∫ x, F x ∂E.2.master q := by
  obtain ⟨V, hV, hr⟩ := exists_bounded_terminalSolution
    (A.evolutionData autonomousWholeDomain_admissible) (τ := τ) F hF (subset_fullspaceStates τ _)
  refine ⟨V, hV, ?_⟩
  rintro q rfl
  rw [realizes_master_eq_terminalMeasure (A.evolutionData autonomousWholeDomain_admissible) hE]
  exact hr q.1.1 q.2.1 ⟨q.1.2.2, q.2.2⟩

/-- Exchange position and velocity, and reverse terminal time into elapsed time. -/
def autonomousReversal (p : Point) : Point := ⟨-p.time, p.velocity, p.position⟩

/-- Reflect physical position without changing elapsed time or velocity. -/
def autonomousPositionReflection (p : Point) : Point :=
  ⟨p.time, -p.position, p.velocity⟩

/-- Physical terminal data use position first, velocity second. -/
def physicalTerminalDatum (F : BoundedBorel (EvolutionAmbientState 1)) :
    BoundedBorel (EvolutionAmbientState 1) :=
  F.pullback Prod.swap measurable_swap

/-- The kinetic scaling keeps physical position translations and does not shift velocity. -/
def returnScaling (r : ℝ) (hr : 0 < r) (X : ℝ) : KineticAffineScaling 1 :=
  ⟨r ^ 2, r, r ^ 3, 0, 0, fun _ => X, 0, by positivity, hr, by positivity⟩

/-- Position reflection converts the generator equation to the source PDE convention. -/
theorem autonomous_generator_positionReflection (a : ℝ → ℝ → ℝ)
    (u : Point → ℝ) (p : Point) :
    autonomousScalarOperator (reflectedAutonomous a) (u ∘ autonomousPositionReflection) p =
      autonomousGeneratorResidual a u (autonomousPositionReflection p) := by
  have hg : kineticPositionGradient (u ∘ autonomousPositionReflection) p =
      -kineticPositionGradient u (autonomousPositionReflection p) := by
    ext i
    let f := fun x => u ⟨p.time, x, p.velocity⟩
    let e := ContinuousLinearEquiv.neg ℝ (M := Vec 1)
    change (fderiv ℝ (f ∘ e) p.position) (basisVec i) =
      -(fderiv ℝ f (-p.position)) (basisVec i)
    rw [e.comp_right_fderiv]
    simp [e]
  rw [autonomousScalarOperator, autonomousGeneratorResidual, hg]
  change kineticTimeDerivative u (autonomousPositionReflection p) +
      p.velocity 0 * (-kineticPositionGradient u (autonomousPositionReflection p) 0) -
      a (-p.position 0) (p.velocity 0) *
        kineticVelocityHessian u (autonomousPositionReflection p) 0 0 = _
  dsimp only [autonomousPositionReflection, Pi.neg_apply]
  ring

/-- The time and coordinate exchange gives the source generator with its literal sign. -/
theorem autonomous_generator_reversal (a : ℝ → ℝ → ℝ) (u : Point → ℝ) (p : Point) :
    autonomousGeneratorResidual a (u ∘ autonomousReversal) p =
      -transportedForwardOperator (evolutionCoefficient a) (identityDrift 1) u
        (autonomousReversal p) := by
  rw [autonomousGeneratorResidual, transportedForwardOperator_apply]
  have ht : kineticTimeDerivative (u ∘ autonomousReversal) p =
      -kineticTimeDerivative u (autonomousReversal p) :=
    deriv_comp_neg (fun r => u ⟨r, p.velocity, p.position⟩) p.time
  rw [ht]
  simp only [matrixContraction, Fin.sum_univ_one, fullKineticCoefficientAt,
    evolutionCoefficient, vecDot, identityDrift]
  change -kineticTimeDerivative u (autonomousReversal p) -
      p.velocity 0 * kineticVelocityGradient u (autonomousReversal p) 0 -
      a (p.position 0) (p.velocity 0) * diffusedHessian u (autonomousReversal p) 0 0 = _
  dsimp only [autonomousReversal, id_eq]
  ring

/-- The supplied whole-space kernel conserves mass for every ordered query. -/
theorem fullspace_mass_one {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (q : EvolutionQuery autonomousWholeDomain (fun _ => 0)): E.2.master q univ = 1 := by
  obtain ⟨u, hu, hr⟩ := fullspace_bounded_smooth_solution A E hE q.1.2.1 (BoundedBorel.const 1) contDiff_const
  have hev := A.evolutionData autonomousWholeDomain_admissible
  -- The constant one is an actual classical solution on the full domain.
  have h1 : IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0) (evolutionCoefficient A.a)
      (identityDrift 1) q.1.2.1 (BoundedBorel.const 1) (fun _ => 1) := by
    refine ⟨⟨|1|, abs_nonneg 1, fun _ _ => le_rfl⟩, continuousOn_const, contDiffOn_const,
      fun p _ => ?_, fun _ _ => rfl, fun p hp => ?_⟩
    · rw [← viscousTransportedOperator_zero, viscousTransportedOperator_const]
    · have h : p.position ∈ frontier (movingDomain (wholeSpace 1) (fun _ => 0) p.time) := hp.2
      rw [movingDomain_wholeSpace, frontier_univ] at h
      exact h.elim
  have h := (h1.eqOn_of_lam (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ) hev.hγ.1 hev.hlam hev.hB_ell
    hev.hb_lipschitz hu ⟨q.2.1, subset_closure q.2.2.1⟩).trans (hr q rfl)
  have hm : (E.2.master q univ).toReal = 1 := by simpa [BoundedBorel.const, Measure.real] using h.symm
  exact (ENNReal.toReal_eq_one_iff _).mp hm

/-- Bounded nonnegative Borel data satisfy the same full-space return comparison. -/
theorem return_time
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) F,
      (∀ z, 0 ≤ F z) → ∀ t s X v ,
      0 < t → 2 * t ≤ s → s ≤ 3 * t → |v| ≤ Real.sqrt t →
      S A t F (X, v) ≤ C * S A s F (X, v) := by
  -- Smooth terminal data satisfy the return comparison at every kinetic scale.
  obtain ⟨C, hC, hsmooth⟩ : ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (F : BoundedBorel Z),
        (∀ z, 0 ≤ F z) → ContDiff ℝ (⊤ : ℕ∞) F →
        ∀ t s X v , 0 < t → 2 * t ≤ s → s ≤ 3 * t → |v| ≤ Real.sqrt t →
        S A t F (X, v) ≤ C * S A s F (X, v) := by
    obtain ⟨C, hC, hunit⟩ := return_time_unit_solution lam Lam hlam hLam
    refine ⟨C, hC, ?_⟩
    intro A F hF0 hF t s X v ht hs hs1 hv
    let r := Real.sqrt t
    have hr : 0 < r := Real.sqrt_pos.mpr ht
    have hr2 : r ^ 2 = t := Real.sq_sqrt ht.le
    have hvn : |v / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr]
      exact (div_le_one hr).mpr hv
    have hslo : 2 ≤ s / t := (le_div_iff₀ ht).mpr (by linarith)
    have hshi := (div_le_iff₀ ht).mpr hs1
    have hspos : 0 < s / t := by linarith
    -- A normalized classical homogeneous solution represents the original canonical action.
    -- The existence assertion is proved from the full-space producer; it is not a premise.
    obtain ⟨U, hu, hrep⟩ : ∃ U , IsNonnegativeHomogeneousSolution
          (returnReflectedCoefficient (returnScaledCoefficient A r X)) U ∧
          ∀ p , 0 < p.time →
            U p = S A (r ^ 2 * p.time) F
              (X - r ^ 3 * p.position 0, r * p.velocity 0) := by
      let E := fullSpaceEvolution A
      let G := physicalTerminalDatum (scalarTerminalDatum F)
      -- Smooth scalar data remain smooth on the terminal-data carrier.
      have scalarTerminalDatum_smooth : ContDiff ℝ (⊤ : ℕ∞) (scalarTerminalDatum F) := by
        apply hF.comp
        unfold scalarState
        fun_prop
      have hG :=
        (scalarTerminalDatum_smooth).comp (contDiff_snd.prodMk contDiff_fst)
      obtain ⟨w, hw, hrep⟩ := fullspace_bounded_smooth_solution A E
        (fullSpaceEvolution_spec A) 0 G hG
      let Φ := returnScaling r hr X
      let W := w ∘ Φ.point
      let U := W ∘ autonomousReversal ∘ autonomousPositionReflection
      have heq (p : Point) (hp : 0 < p.time) :
          U p = S A (r ^ 2 * p.time) F
            (X - r ^ 3 * p.position 0, r * p.velocity 0) := by
        have ht : 0 ≤ r ^ 2 * p.time := by positivity
        have hpoint : Φ.point (autonomousReversal (autonomousPositionReflection p)) =
            ⟨-(r ^ 2 * p.time), fun _ => r * p.velocity 0,
              fun _ => X - r ^ 3 * p.position 0⟩ := by
          apply KineticPoint.ext
          · simp [Φ, returnScaling, KineticAffineScaling.point,
              KineticAffineScaling.time, autonomousReversal, autonomousPositionReflection]
          · funext i
            rw [Fin.eq_zero i]
            simp [Φ, returnScaling, KineticAffineScaling.point,
              KineticAffineScaling.position, autonomousReversal, autonomousPositionReflection]
          · funext i
            rw [Fin.eq_zero i]
            simp [Φ, returnScaling, KineticAffineScaling.point,
              KineticAffineScaling.transport, autonomousReversal,
              autonomousPositionReflection, sub_eq_add_neg]
        dsimp only [U, W, Function.comp_apply]
        rw [hpoint]
        unfold S fullSpaceAction
        split
        · exact hrep (wholeSpaceQuery (-(r ^ 2 * p.time)) 0 (neg_nonpos.mpr ht)
          (fun _ => r * p.velocity 0) (fun _ => X - r ^ 3 * p.position 0)) rfl
        · rename_i h
          exact False.elim (h ht)
      let O : Set Point := {p | 0 < p.time}
      let T := fun q =>
        (-(r ^ 2 * evolutionTimeCoord 1 q), r • transportedCoord 1 q,
          (fun _ => X) - r ^ 3 • diffusedCoord 1 q)
      have hT : ContDiff ℝ (⊤ : ℕ∞) T := by fun_prop
      have hmaps : MapsTo T (evolutionHomeomorph 1 ⁻¹' O)
          (evolutionPastInteriorRaw autonomousWholeDomain (fun _ => 0) 0) := by
        intro q hq
        refine ⟨?_, ?_⟩
        · change 0 < evolutionTimeCoord 1 q at hq
          nlinarith [sq_pos_of_pos hr]
        · change r • transportedCoord 1 q ∈ movingDomain (wholeSpace 1) (fun _ => 0) _
          rw [movingDomain_wholeSpace]
          trivial
      have hraw := hw.2.2.1.comp hT.contDiffOn hmaps
      have hreg : IsKineticC112On U O := by
        apply isKineticC112On_of_contDiffOn (isOpen_lt continuous_const continuous_time)
        convert hraw using 1
        funext q
        dsimp [U, W, Φ, returnScaling, KineticAffineScaling.point,
          KineticAffineScaling.time, KineticAffineScaling.position,
          KineticAffineScaling.transport, autonomousReversal,
          autonomousPositionReflection, T]
        congr 1
        apply KineticPoint.ext
        · ring
        · funext i
          change 0 + r * transportedCoord 1 q i = r * transportedCoord 1 q i
          ring
        · funext i
          change X + (r ^ 2 * -q 0) * 0 + r ^ 3 * -(diffusedCoord 1 q i) =
            X - r ^ 3 * diffusedCoord 1 q i
          ring
      obtain ⟨M, hM, hbound⟩ := F.exists_bound
      refine ⟨U, ⟨⟨M, ?_⟩, ?_, hreg, ?_⟩, heq⟩
      · intro p hp
        rw [heq p hp, S_eq_integral A _ (by positivity)]
        -- The physical terminal kernel has total mass one at nonnegative elapsed times.
        have Kphysical_mass_one : Kphysical A (r ^ 2 * p.time) ((X - r ^ 3 * p.position 0, r * p.velocity 0)) univ = 1 := by
          unfold Kphysical
          rw [dite_eq_left (by positivity), Measure.map_apply (by unfold scalarState; fun_prop)
            MeasurableSet.univ, preimage_univ]
          exact fullspace_mass_one A _ (fullSpaceEvolution_spec A) _
        exact abs_integral_boundedBorel_le F _
          (Kphysical_mass_one).le hM hbound
      · intro p hp
        rw [heq p hp, S_eq_integral A _ (by positivity)]
        exact integral_nonneg hF0
      · intro p hp
        change autonomousScalarOperator (reflectedAutonomous (returnScaledCoefficient A r X).a)
          ((W ∘ autonomousReversal) ∘ autonomousPositionReflection) p = 0
        rw [autonomous_generator_positionReflection, autonomous_generator_reversal]
        let q := autonomousReversal (autonomousPositionReflection p)
        have hq : Φ.point q ∈ evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) 0 := by
          refine ⟨?_, ?_⟩
          · change 0 + r ^ 2 * (-p.time) < 0
            nlinarith [sq_pos_of_pos hr]
          · change (Φ.point q).position ∈ movingDomain (wholeSpace 1) (fun _ => 0) _
            rw [movingDomain_wholeSpace]
            trivial
        have hrawmem : rawPoint (Φ.point q) ∈
            evolutionPastInteriorRaw autonomousWholeDomain (fun _ => 0) 0 := hq
        have hopen : IsOpen (evolutionPastInteriorRaw autonomousWholeDomain (fun _ => 0) 0) := by
          have he : evolutionPastInteriorRaw autonomousWholeDomain (fun _ => 0) 0 =
              {x | x.1 < 0} := by
            ext x
            simp [evolutionPastInteriorRaw, autonomousWholeDomain, movingDomain]
          rw [he]
          exact isOpen_lt continuous_fst continuous_const
        have hw2 := (hw.2.2.1.contDiffAt (hopen.mem_nhds hrawmem)).of_le
          (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
        have hscaled := KineticAffineScaling.transportedForwardOperator_comp_point (Φ := Φ)
            (evolutionCoefficient A.a) (identityDrift 1) hw2
        -- Kinetic scaling preserves the identity drift exactly.
        have returnScaling_drift : (returnScaling r hr X).drift (identityDrift 1) = identityDrift 1 := by
          funext y
          ext i
          simp [KineticAffineScaling.position,
            returnScaling, identityDrift]
          field_simp
        -- The scaled full coefficient is the literal autonomous coefficient of the scaled scalar.
        have returnScaling_coefficient : (returnScaling r hr X).coefficient (evolutionCoefficient A.a) =
              evolutionCoefficient (returnScaledCoefficient A r X).a := by
          ext s y z i j
          simp [KineticAffineScaling.position, KineticAffineScaling.transport,
            returnScaling, evolutionCoefficient, returnScaledCoefficient, hr.ne']
        rw [returnScaling_coefficient, returnScaling_drift] at hscaled
        rw [show transportedForwardOperator (evolutionCoefficient (returnScaledCoefficient A r X).a)
            (identityDrift 1) W q = r ^ 2 *
              transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) w
                (Φ.point q) from hscaled,
          hw.2.2.2.1 _ hq, mul_zero, neg_zero]
    have hstar : point (s / t) 0 (v / r) ∈ returnFutureRegion :=
      ⟨⟨hslo, hshi⟩, by simp [point, return_norm_one],
        by simpa [point, return_norm_one] using hvn.trans (by norm_num)⟩
    have h := hunit _ U hu (v / r) hvn _ hstar
    rw [hrep _ (by norm_num [point]), hrep _ hspos] at h
    have hrv : r * (v / r) = v := by field_simp
    have hst : t * (s / t) = s := by field_simp
    simpa [point, hr2, hrv, hst] using h
  refine ⟨C, hC, ?_⟩
  intro A F hF0 t s X v ht hs hs1 hv
  apply return_time_borel_of_smooth_tests C hC.le A t s ht.le
    (by linarith) (X, v) ?_ F hF0
  grind

/-- A noninitial cell is precisely its slab truncated at the observation horizon. -/
theorem enlargedPositionVisitMass_eq_truncated_slab
    (nu : Measure Point) (c : Clock) (s x T : ℝ) (j : ℕ) (k : ℤ)
    (hj : j ≠ 0) (hs : ∀ᵐ p ∂nu, p.time < s + T) :
    enlargedPositionVisitMass nu c s x j k =
      enlargedPositionSlabMass nu c s x ((j : ℝ) * c.r ^ 2)
        (min (((j : ℝ) + 1) * c.r ^ 2) T) k := by
  unfold enlargedPositionVisitMass enlargedPositionSlabMass
  congr 1
  apply measure_congr
  filter_upwards [hs] with p hp
  apply propext
  simp only [mem_inter_iff, enlargedStartCell, enlargedTimeBin, hj, ite_false,
    mem_ofPred_eq, mem_Ioc]
  have he : s + min (((j : ℝ) + 1) * c.r ^ 2) T =
      min (s + ((j : ℝ) + 1) * c.r ^ 2) (s + T) := (min_add_add_left s _ _).symm
  rw [he, le_min_iff]
  have hple := hp.le
  tauto

/-- Each cell mass is bounded by its time-bin count for any finite measure. -/
theorem enlargedPositionVisitMass_le_timeVisitMass (nu : Measure Point) [IsFiniteMeasure nu]
    (c : Clock) (s x : ℝ) (j : ℕ) (k : ℤ) :
    enlargedPositionVisitMass nu c s x j k ≤ enlargedTimeVisitMass nu c s j := by
  apply ENNReal.toReal_mono (measure_ne_top nu _)
  apply measure_mono
  intro p hp
  exact ⟨hp.1.1, hp.2⟩

/-- The source box indicator as an actual bounded Borel physical terminal datum. -/
def boxIndicatorDatum (A0 r Y : ℝ) : BoundedBorel (EvolutionAmbientState 1) := by
  let f := (box A0 r Y).indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator (box_measurable A0 r Y)
  have hm : Measurable (fun x : EvolutionAmbientState 1 => (x.1 0,x.2 0)) :=
    (measurable_pi_apply 0 |>.comp measurable_fst).prodMk
      (measurable_pi_apply 0 |>.comp measurable_snd)
  refine ⟨fun x => f (x.1 0,x.2 0), hf.comp hm, 1, zero_le_one, ?_⟩
  intro x
  by_cases hx : (x.1 0,x.2 0) ∈ box A0 r Y
  · change |(box A0 r Y).indicator (fun _ => 1) (x.1 0,x.2 0)| ≤ 1
    rw [indicator_of_mem hx, abs_one]
  · change |(box A0 r Y).indicator (fun _ => 1) (x.1 0,x.2 0)| ≤ 1
    rw [indicator_of_notMem hx, abs_zero]
    exact zero_le_one

/-- The kinetic scaling identity converts occupation decay to a dimensionless time ratio. -/
theorem box_decay_scaling {r t alpha : ℝ} (hr : 0 < r) (ht : 0 < t) :
    r ^ (gamma alpha) * t ^ (alpha / 2) / t = (t / r ^ 2) ^ (-gamma alpha / 2) := by
  have he : -gamma alpha / 2 = alpha / 2 - 1 := by dsimp only [gamma]; ring
  rw [Real.div_rpow ht.le (sq_nonneg r), he, Real.rpow_sub_one ht.ne']
  have hp : (r ^ 2) ^ (alpha / 2 - 1) = r ^ (-gamma alpha) := by
    rw [← Real.rpow_natCast_mul hr.le]
    grind
  rw [hp, Real.rpow_neg hr.le]
  field_simp

/-- Negative powers yield the source's `1+t/r²` decay, with a uniform large-time factor. -/
theorem box_decay_large_comparison {x g : ℝ} (hx : 1 ≤ x) (hg : 0 ≤ g) :
    x ^ (-g / 2) ≤ 2 ^ (g / 2) * (1 + x) ^ (-g / 2) := by
  have hx0 : 0 < x := by linarith
  have hh := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith : 1 + x ≤ 2 * x)
    (by linarith : -g / 2 ≤ 0)
  rw [Real.mul_rpow (by norm_num) hx0.le] at hh
  have he : (2 : ℝ) ^ (g / 2) * 2 ^ (-g / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    rw [show g / 2 + -g / 2 = 0 by ring, Real.rpow_zero]
  simpa [← mul_assoc, he] using mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (g / 2))

/-- The source semigroup indicator action is exactly the finite physical-kernel box mass. -/
theorem box_action_eq_fullSpaceAction {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E)
    (z : Z) (t : NNReal) (A0 r Y : ℝ) :
    (kernelXV E t z (box A0 r Y)).toReal =
      fullSpaceAction E (boxIndicatorDatum A0 r Y) ⟨t, fun _ => z.1, fun _ => z.2⟩ := by
  rw [fullSpaceAction_eq_zeroTime A E hE _ _ t.property]
  let f := (box A0 r Y).indicator (fun _ => (1 : ℝ))
  change (kernelXV E t z (box A0 r Y)).toReal =
    ∫ x, f (nativeToXV x) ∂E.2.master (wholeQuery t z)
  rw [← integral_map nativeToXV_measurable.aemeasurable
    ((measurable_const.indicator (box_measurable A0 r Y)).aestronglyMeasurable )]
  exact (integral_indicator_one (box_measurable A0 r Y)).symm

/-- The source gauge, using the existing Bellman geometry. -/
def rho (z : Z) : ℝ := Real.rpow (z.1^2+z.2^6) (1/6)

/-- The singular extended weight retains infinite value at the origin. -/
def rhoWeight (g : ℝ) (z : Z) : ENNReal := (ENNReal.ofReal (rho z))^(-g)

/-- Real box actions are genuinely integrable over finite time intervals. -/
theorem box_action_integrableOn (E : FullSpaceEvolution) (z : Z) (A0 r Y T : ℝ) :
    IntegrableOn (fun t => (kernelXV E (Real.toNNReal t) z (box A0 r Y)).toReal)
      (Ioc 0 T) := by
  have ht : volume (Ioc 0 T) ≠ ⊤ := by
    simp
  apply Integrable.mono' (integrableOn_const (C := (1 : ℝ)) ht) (kernelXV_realTime_measurable E z _ (box_measurable A0 r Y)).ennreal_toReal.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ (box A0 r Y))).trans
    (kernelXV_mass_le_one E (Real.toNNReal t) z))

/-- The extended and source real box occupations agree, with finiteness established first. -/
theorem box_occupation_ofReal_integral (E : FullSpaceEvolution) (z : Z) (A0 r Y T : ℝ) :
    ENNReal.ofReal (∫ t in Ioc 0 T,
      (kernelXV E (Real.toNNReal t) z (box A0 r Y)).toReal) =
      ∫⁻ t in Ioc 0 T, kernelXV E (Real.toNNReal t) z (box A0 r Y) := by
  rw [ofReal_integral_eq_lintegral_ofReal (box_action_integrableOn E z A0 r Y T)
    (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
  apply lintegral_congr
  intro t
  exact ENNReal.ofReal_toReal (ne_of_lt (((measure_mono (subset_univ (box A0 r Y))).trans
    (kernelXV_mass_le_one E (Real.toNNReal t) z)).trans_lt ENNReal.one_lt_top))

/-- On the source box the singular weight dominates its indicator, including the origin. -/
theorem box_indicator_le_weight {A0 r Y g : ℝ} (hA0 : 0 < A0) (hr : 0 < r)
    (hg : 0 ≤ g) (z : Z) :
    (box A0 r Y).indicator (fun _ => 1) z ≤
      ENNReal.ofReal (((A0^2+A0^6)^(1/6 : ℝ)*r)^g)*rhoWeight g (z.1-Y,z.2) := by
  by_cases hz : z ∈ box A0 r Y
  · rw [indicator_of_mem hz]
    let D := (A0^2+A0^6)^(1/6 : ℝ)*r
    have hD : 0 < D := by positivity
    -- The literal box has the precise homogeneous gauge radius.
    have box_rho_le : rho (z.1-Y,z.2) ≤ (A0^2+A0^6)^(1/6 : ℝ)*r := by
      have hx := pow_le_pow_left₀ (abs_nonneg (z.1-Y)) hz.1 2
      have hv := pow_le_pow_left₀ (abs_nonneg z.2) hz.2 6
      rw [sq_abs] at hx
      rw [pow_abs, abs_of_nonneg (Even.pow_nonneg (by decide) z.2)] at hv
      have hs : (z.1-Y)^2+z.2^6 ≤ (A0^2+A0^6)*r^6 := by
        linarith
      have ha : 0 ≤ A0^2+A0^6 := by positivity
      have he : (r^6)^(1/6 : ℝ) = r := by
        convert Real.pow_rpow_inv_natCast hr.le (by decide : (6 : ℕ) ≠ 0) using 1
        norm_num
      have hm := Real.mul_rpow (z := (1/6 : ℝ)) ha (pow_nonneg hr.le 6)
      rw [he] at hm
      exact (Real.rpow_le_rpow (bellmanGaugePower_nonneg (z.1-Y,z.2)) hs
        (by norm_num)).trans_eq hm
    have hi := ENNReal.inv_le_inv' ((ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal (box_rho_le)) hg).trans_eq
          (ENNReal.ofReal_rpow_of_pos hD))
    rw [← ENNReal.rpow_neg] at hi
    calc
      1 = ENNReal.ofReal (D^g)*(ENNReal.ofReal (D^g))⁻¹ :=
        (ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hD _)).ne' ENNReal.ofReal_lt_top.ne).symm
      _ ≤ _ := mul_le_mul le_rfl hi bot_le bot_le
  simp_all

/-- Every measure's source-box mass is dominated by its extended singular integral. -/
theorem box_measure_le_weight (mu : Measure Z) {A0 r Y g : ℝ}
    (hA0 : 0 < A0) (hr : 0 < r) (hg : 0 ≤ g) :
    mu (box A0 r Y) ≤ ENNReal.ofReal (((A0^2+A0^6)^(1/6 : ℝ)*r)^g)*
      ∫⁻ z, rhoWeight g (z.1-Y,z.2) ∂mu := by
  rw [← lintegral_indicator_one (box_measurable A0 r Y)]
  apply (lintegral_mono (box_indicator_le_weight hA0 hr hg)).trans_eq
  exact lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne

/-- The open punctured product plane. -/
def bellmanPuncturedSet : Set (ℝ × ℝ) := {q | q ≠ (0, 0)}

/-- The literal C² homogeneity property used in the source separation argument. -/
def IsBellmanHomogeneous (alpha : ℝ) (phi : (ℝ × ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ 2 phi bellmanPuncturedSet ∧
    ∀ r , 0 < r → ∀ q ∈ bellmanPuncturedSet,
      phi (bellmanPlaneDilation r q) = r ^ alpha * phi q

/-- The position directional derivative. -/
def bellmanDx (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ phi q (1, 0)

/-- The velocity directional derivative. -/
def bellmanDv (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ phi q (0, 1)

/-- The second velocity derivative. -/
def bellmanDvv (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ (bellmanDv phi) q (0, 1)

/-- The constant-diffusion operator in the source sign convention. -/
def bellmanOperator (b : ℝ) (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  q.2 * bellmanDx phi q + b * bellmanDvv phi q

/-- The closed source diffusion interval. -/
abbrev BellmanCoefficient (lam Lam : ℝ) := {b // b ∈ Icc lam Lam}

/-- The source coefficient interval is a compact carrier. -/
instance (lam Lam : ℝ) : CompactSpace (BellmanCoefficient lam Lam) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- The source sphere is nonempty, independently of the coefficient interval. -/
instance : Nonempty BellmanSphere := by
  refine ⟨⟨(1, 0), ?_⟩⟩
  norm_num [bellmanGauge, bellmanGaugePower]

/-- Positive dilation preserves the punctured plane. -/
theorem bellmanPlaneDilation_ne_zero (r : ℝ) (hr : 0 < r) (q : ℝ × ℝ)
    (hq : q ≠ (0, 0)) : bellmanPlaneDilation r q ≠ (0, 0) := by
  intro h
  apply hq
  exact Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left (pow_ne_zero 3 hr.ne'))
    ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hr.ne')

/-- A point on the anisotropic sphere is away from the origin. -/
theorem BellmanSphere.ne_zero (z : BellmanSphere) : z.val ≠ (0, 0) := by
  intro hz
  have h := z.property
  rw [hz] at h
  norm_num [bellmanGauge, bellmanGaugePower] at h

/-- Positive radial dilation of a unit-gauge point stays away from the origin. -/
theorem sphereRadialPoint_ne_zero {lam Lam : ℝ}
    (w : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam)) :
    bellmanPlaneDilation w.1.val w.2.1.val ≠ (0, 0) :=
  bellmanPlaneDilation_ne_zero w.1.val w.1.property w.2.1.val w.2.1.ne_zero

/-- The radial projection uses the source's anisotropic dilation. -/
def sphereRadialPoint {lam Lam : ℝ}
    (w : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam)) :
    BellmanPuncturedPlane :=
  ⟨bellmanPlaneDilation w.1.val w.2.1.val, sphereRadialPoint_ne_zero w⟩

/-- The radial weight has exponent one minus the homogeneous function degree. -/
def bellmanRadiusWeight (alpha : ℝ) : BellmanPositiveTime → ENNReal :=
  fun r => ENNReal.ofReal (r.val ^ (1 - alpha))

/-- The source's weighted positive radial volume. -/
def bellmanRadiusMeasure (alpha : ℝ) : Measure BellmanPositiveTime :=
  bellmanPositiveTimeVolume.withDensity (bellmanRadiusWeight alpha)

/-- The first radial adjoint measure is the actual radial pushforward. -/
def radialMu {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) :
    Measure BellmanPuncturedPlane :=
  Measure.map sphereRadialPoint ((bellmanRadiusMeasure alpha).prod pi)

/-- Continuous radial weights are finite on every compact subset of positive radii. -/
instance bellmanRadiusMeasure_finiteOnCompacts (alpha : ℝ) :
    IsFiniteMeasureOnCompacts (bellmanRadiusMeasure alpha) := bellman_withDensity_finiteOnCompacts bellmanPositiveTimeVolume _ (continuous_subtype_val.rpow_const (fun r => Or.inl r.property.ne'))

/-- Positive radial weighted volume is sigma finite on the open radius carrier. -/
instance bellmanRadiusMeasure_sigmaFinite (alpha : ℝ) :
    SigmaFinite (bellmanRadiusMeasure alpha) := by
  let : LocallyCompactSpace BellmanPositiveTime := isOpen_Ioi.locallyCompactSpace
  infer_instance

/-- The radial projection is continuous on its actual product carrier. -/
theorem continuous_sphereRadialPoint (lam Lam : ℝ) :
    Continuous (sphereRadialPoint (lam := lam) (Lam := Lam)) := by
  apply Continuous.subtype_mk
  unfold bellmanPlaneDilation
  fun_prop

/-- The radius coordinate is exactly the gauge of the projected point. -/
theorem sphereRadialPoint_gauge {lam Lam : ℝ}
    (w : BellmanPositiveTime × (BellmanSphere × BellmanCoefficient lam Lam)) :
    bellmanGauge (sphereRadialPoint w).val = w.1.val := by
  rw [sphereRadialPoint, bellmanGauge_dilation _ w.1.property, w.2.1.property, mul_one]

/-- On the punctured plane the gauge is a continuous positive radius coordinate. -/
def bellmanGaugeRadius (q : BellmanPuncturedPlane) : BellmanPositiveTime :=
  ⟨bellmanGauge q.val, bellmanGauge_pos q.val q.property⟩

/-- The positive gauge radius is continuous. -/
theorem continuous_bellmanGaugeRadius : Continuous bellmanGaugeRadius :=
  (bellmanGauge_continuous.comp continuous_subtype_val).subtype_mk _

/-- The source radial projection is proper because its radius is recovered by the gauge. -/
theorem isProperMap_sphereRadialPoint (lam Lam : ℝ) :
    IsProperMap (sphereRadialPoint (lam := lam) (Lam := Lam)) := by
  apply isProperMap_of_comp_of_t2 (continuous_sphereRadialPoint lam Lam)
    continuous_bellmanGaugeRadius
  have he : bellmanGaugeRadius ∘ (sphereRadialPoint (lam := lam) (Lam := Lam)) =
      Prod.fst := by
    funext w
    exact Subtype.ext (sphereRadialPoint_gauge w)
  rw [he]
  exact isProperMap_fst_of_compactSpace

/-- A proper continuous map preserves finite mass on compact subsets. -/
theorem bellman_proper_map_finiteOnCompacts {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    [BorelSpace A] [BorelSpace B] [T2Space B]
    (f : A → B) (hf : IsProperMap f) (mu : Measure A)
    [IsFiniteMeasureOnCompacts mu] : IsFiniteMeasureOnCompacts (Measure.map f mu) where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply hf.continuous.measurable hK.measurableSet]
    exact (hf.isCompact_preimage hK).measure_lt_top

/-- The first radial measure is finite on compact subsets of the punctured plane. -/
instance radialMu_finiteOnCompacts {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi] :
    IsFiniteMeasureOnCompacts (radialMu alpha pi) :=
  bellman_proper_map_finiteOnCompacts _ (isProperMap_sphereRadialPoint lam Lam) _

/-- The second radial adjoint measure includes the actual diffusion coefficient density. -/
def radialEta {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) :
    Measure BellmanPuncturedPlane :=
  Measure.map sphereRadialPoint (((bellmanRadiusMeasure alpha).prod pi).withDensity
    (fun w => ENNReal.ofReal w.2.2.val))

/-- The second radial measure is finite on compact subsets of the punctured plane. -/
instance radialEta_finiteOnCompacts {lam Lam : ℝ} (alpha : ℝ)
    (pi : Measure (BellmanSphere × BellmanCoefficient lam Lam)) [IsFiniteMeasure pi] :
    IsFiniteMeasureOnCompacts (radialEta alpha pi) := by
  -- The coefficient-weighted product is finite on compact subsets before projection.
  have bellmanRadialEtaProduct_finiteOnCompacts : IsFiniteMeasureOnCompacts (((bellmanRadiusMeasure alpha).prod pi).withDensity
        (fun w => ENNReal.ofReal w.2.2.val)) := bellman_withDensity_finiteOnCompacts ((bellmanRadiusMeasure alpha).prod pi) _ (by fun_prop)
  let := bellmanRadialEtaProduct_finiteOnCompacts
  exact bellman_proper_map_finiteOnCompacts _ (isProperMap_sphereRadialPoint lam Lam) _

/-- Admissible degrees for the source's unnormalized ellipticity interval. -/
def bellmanDegrees (lam Lam : ℝ) : Set ℝ :=
  {β | ∃ μ η : Measure BellmanPuncturedPlane, IsBellmanAdjointPair lam Lam β μ η}

/-- The source interval implies positivity and places the radial pair above the adjoint exponent. -/
theorem bellman_barrier_parameter_range (lam Lam : ℝ) (hlam : 0 < lam)
    (hLam : lam ≤ Lam) (alpha : ℝ)
    (ha : bellmanAdjointExponent (Lam / lam) - 2 < alpha)
    (ha1 : alpha < 1) :
    0 < alpha ∧ alpha < 1 ∧
      bellmanAdjointExponent (Lam / lam) < 2 + alpha := by
  have ht := bellmanAdjointExponent_two_le (Lam / lam)
    (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam)
  exact ⟨by linarith, ha1, by linarith⟩

/-- The strictly positive cone in the uniform continuous-function space. -/
def bellmanPositiveCone {X : Type*} [TopologicalSpace X] : Set C(X, ℝ) := {f | ∀ x, 0 < f x}

/-- The punctured carrier is open. -/
theorem bellmanPuncturedSet_isOpen : IsOpen bellmanPuncturedSet := isOpen_ne_fun
  continuous_id continuous_const

/-- C² homogeneity gives a C¹ directional derivative on the punctured plane. -/
theorem IsBellmanHomogeneous.directional_contDiffOn {alpha : ℝ}
    {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi) (e : ℝ × ℝ) :
    ContDiffOn ℝ 1 (fun q => fderiv ℝ phi q e) bellmanPuncturedSet := (h.1.fderiv_of_isOpen bellmanPuncturedSet_isOpen (by norm_num)).clm_apply
    contDiffOn_const

/-- Each first jet is continuous on the source carrier. -/
theorem IsBellmanHomogeneous.dx_continuousOn {alpha : ℝ}
    {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi) :
    ContinuousOn (bellmanDx phi) bellmanPuncturedSet :=
  (h.directional_contDiffOn (1, 0)).continuousOn

/-- The second velocity jet is continuous on the source carrier. -/
theorem IsBellmanHomogeneous.dvv_continuousOn {alpha : ℝ}
    {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi) :
    ContinuousOn (bellmanDvv phi) bellmanPuncturedSet := ((h.directional_contDiffOn (0, 1)).fderiv_of_isOpen
    bellmanPuncturedSet_isOpen (m := 0) (by norm_num)).continuousOn.clm_apply
    continuousOn_const

/-- The Bellman expression is continuous on the sphere and coefficient interval. -/
theorem IsBellmanHomogeneous.image_continuous {alpha lam Lam : ℝ}
    {phi : (ℝ × ℝ) → ℝ} (h : IsBellmanHomogeneous alpha phi) :
    Continuous (fun w : BellmanSphere × BellmanCoefficient lam Lam =>
      bellmanOperator w.2.val phi w.1.val) := by
  have hz : Continuous (fun w : BellmanSphere × BellmanCoefficient lam Lam => w.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hm : MapsTo (fun w : BellmanSphere × BellmanCoefficient lam Lam => w.1.val)
      univ bellmanPuncturedSet := fun w _ => w.1.ne_zero
  exact ((continuous_snd.comp hz).mul (continuousOn_univ.mp (h.dx_continuousOn.comp hz.continuousOn hm))).add
    ((continuous_subtype_val.comp continuous_snd).mul (continuousOn_univ.mp (h.dvv_continuousOn.comp hz.continuousOn hm)))

/-- The continuous image of one C² homogeneous function. -/
def bellmanImage {alpha : ℝ} (lam Lam : ℝ) (phi : (ℝ × ℝ) → ℝ)
    (h : IsBellmanHomogeneous alpha phi) : C(BellmanSphere × BellmanCoefficient lam Lam, ℝ) :=
  ⟨fun w => bellmanOperator w.2.val phi w.1.val, h.image_continuous⟩

/-- C² homogeneous functions form a genuine linear subspace of ambient functions. -/
def bellmanHomogeneousSpace (alpha : ℝ) : Submodule ℝ ((ℝ × ℝ) → ℝ) where
  carrier := {phi | IsBellmanHomogeneous alpha phi}
  zero_mem' := by
    refine ⟨contDiffOn_const, ?_⟩
    simp
  add_mem' := by
    intro phi psi hphi hpsi
    refine ⟨hphi.1.add hpsi.1, ?_⟩
    intro r hr q hq
    simp [hphi.2 r hr q hq, hpsi.2 r hr q hq, mul_add]
  smul_mem' := by
    intro c phi hphi
    refine ⟨contDiffOn_const.smul hphi.1, ?_⟩
    intro r hr q hq
    simp [smul_eq_mul, hphi.2 r hr q hq]
    ring

/-- The first directional derivative respects addition on the punctured carrier. -/
theorem bellman_directional_add {alpha : ℝ} {phi psi : (ℝ × ℝ) → ℝ}
    (hf : IsBellmanHomogeneous alpha phi) (hg : IsBellmanHomogeneous alpha psi)
    (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) (e : ℝ × ℝ) :
    fderiv ℝ (phi + psi) q e = fderiv ℝ phi q e + fderiv ℝ psi q e := by
  rw [fderiv_add ((hf.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
    (by norm_num)) ((hg.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).differentiableAt
    (by norm_num)), add_apply]

/-- Scalar multiplication commutes with the second velocity derivative. -/
theorem bellmanDvv_smul (c : ℝ) (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) :
    bellmanDvv (c • phi) q = c * bellmanDvv phi q := by
  have he : bellmanDv (c • phi) = c • bellmanDv phi := by
    funext z
    simp [bellmanDv, fderiv_const_smul_field, smul_eq_mul]
  simp [bellmanDvv, he, fderiv_const_smul_field, smul_apply]

end KineticAleksandrovChallenge
