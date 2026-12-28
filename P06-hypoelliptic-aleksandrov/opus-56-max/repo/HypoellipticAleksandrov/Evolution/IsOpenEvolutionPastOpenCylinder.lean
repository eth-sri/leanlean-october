module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.EventuallyJointTerminalProbeSliceAdmissible
public import HypoellipticAleksandrov.Evolution.TerminalValue
public import HypoellipticAleksandrov.Evolution.MeasurableOfIntegralMeasurable
public import HypoellipticAleksandrov.Evolution.MeasurableMeasureFamilyOfSmoothTests
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Evolution.IntegralRegularizedAdjointOfJets
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ProbabilityTheory ENNReal MatrixOrder CompactlySupported Matrix

namespace KineticAleksandrovChallenge

/-- Integrating a smooth compact graph-supported time-state probe against the terminal
measure at its own terminal time is jointly Borel measurable. -/
theorem measurable_joint_terminal_probe {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (Φ : BoundedBorel (ℝ × EvolutionAmbientState n))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hc : HasCompactSupport Φ)
    (hs : tsupport Φ ⊆ {z |
      z.2 ∈ evolutionStateSet Ω γ z.1}) :
    Measurable (fun q => ∫ x, Φ (q.1.2.1, x) ∂(terminalMeasure hev q)) := by
  let A (j : ℕ) (q : EvolutionQuery Ω γ) := validTerminalProbeIntegral n Ω γ (terminalMeasure hev)
    (jointTerminalProbeSlice Φ (terminalTimeMesh j q.1.2.1)) q
  have hA (j : ℕ) : Measurable (A j) := by
    apply measurable_countable_lookup
      (fun q => terminalTimeMeshIndex j q.1.2.1)
      (fun k q => validTerminalProbeIntegral n Ω γ (terminalMeasure hev)
        (jointTerminalProbeSlice Φ (k / (j + 1))) q)
    · intro k
      obtain ⟨hr, hcompact⟩ := jointTerminalProbeSlice_regular Φ hΦ hc
        (k / (j + 1))
      exact measurable_valid_terminal_probe hev _ hr hcompact
    · exact (measurable_terminalTimeMeshIndex j).comp
        (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))
  apply measurable_of_tendsto_metrizable hA
  apply tendsto_pi_nhds.mpr
  intro q
  have : IsFiniteMeasure (terminalMeasure hev q) := ⟨(terminalMeasure_spec hev q).1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨C, _, hC⟩ := Φ.exists_bound
  apply (tendsto_integral_of_dominated_convergence
    
     (fun _ => C)
    (fun j => (Φ.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const C)
    (fun j => Eventually.of_forall fun x => by
      simp_all)
    (Eventually.of_forall fun x => hΦ.continuous.continuousAt.tendsto.comp
      ((tendsto_terminalTimeMesh q.1.2.1).prodMk_nhds tendsto_const_nhds))).congr'
  filter_upwards [((tendsto_terminalTimeMesh q.1.2.1).eventually
    (eventually_jointTerminalProbeSlice_admissible
      (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ) Φ hΦ hc hs q.1.2.1))] with j hj
  exact (ite_eq_left hj).symm

/-- The terminal measure family is jointly Borel on the actual valid
query subtype, including the equal-time endpoint. -/
theorem measurable_terminalMeasure {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) : Measurable (fun q : EvolutionQuery Ω γ => terminalMeasure hev q) := by
  have hmass (q : EvolutionQuery Ω γ) : terminalMeasure hev q univ ≤ 1 :=
    (terminalMeasure_spec hev q).1
  have (q : EvolutionQuery Ω γ) : IsFiniteMeasure (terminalMeasure hev q) :=
    ⟨(hmass q).trans_lt ENNReal.one_lt_top⟩
  apply measurable_measure_family_of_smooth_tests (terminalMeasure hev) hmass
  intro f hf
  -- Integrals of arbitrary bounded ambient smooth probes against the terminal measures
  -- are jointly measurable, without any terminal-support premise on the probe.
  show Measurable (fun q => ∫ x, (compactProbeDatum f) x ∂(terminalMeasure hev q))
  obtain ⟨χ, hχ, hb, _, hcover⟩ := exists_increasing_smooth_interior_cutoffs
    (isOpen_terminal_state_graph (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ) hev.hγ.1)
  obtain ⟨C, hC0, hC⟩ := (compactProbeDatum f).exists_bound
  have hbound (j : ℕ) (z : ℝ × EvolutionAmbientState n) : |χ j z * (compactProbeDatum f) z.2| ≤ C := by
    rw [abs_mul, abs_of_nonneg (hb j z).1]
    exact (mul_le_mul_of_nonneg_right (hb j z).2 (abs_nonneg _)).trans
      (by grind)
  let Φ (j : ℕ) : BoundedBorel (ℝ × EvolutionAmbientState n) :=
    ⟨fun z => χ j z * (compactProbeDatum f) z.2,
      ((hχ j).1.continuous.measurable.mul ((compactProbeDatum f).measurable.comp measurable_snd)),
      ⟨C, hC0, hbound j⟩⟩
  have hΦr (j : ℕ) :=
    (hχ j).1.mul (hf.comp contDiff_snd)
  have hΦc (j : ℕ) : HasCompactSupport (Φ j) := (hχ j).2.1.mul_right
  have hΦs (j : ℕ) : tsupport (Φ j) ⊆
      {z : ℝ × EvolutionAmbientState n | z.2 ∈ evolutionStateSet Ω γ z.1} :=
    tsupport_mul_subset_left.trans (hχ j).2.2
  apply measurable_of_tendsto_metrizable
    (fun j => measurable_joint_terminal_probe hev (Φ j) (hΦr j) (hΦc j) (hΦs j))
  apply tendsto_pi_nhds.mpr
  intro q
  have hspec := terminalMeasure_spec hev q
  have : IsFiniteMeasure (terminalMeasure hev q) := ⟨hspec.1.trans_lt ENNReal.one_lt_top⟩
  have ha : ∀ᵐ x ∂(terminalMeasure hev q), x ∈ evolutionStateSet Ω γ q.1.2.1 := by
    apply ae_iff.mpr
    change (terminalMeasure hev q) (evolutionStateSet Ω γ q.1.2.1)ᶜ = 0
    rw [← hspec.2.1, Measure.restrict_apply (measurableSet_evolutionStateSet_of_isOpen (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ)).compl]
    simp
  apply tendsto_integral_of_dominated_convergence
      (fun _ => C)
    (fun j => ((Φ j).measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const C)
    (fun j => Eventually.of_forall fun x => hbound j (q.1.2.1, x))
  filter_upwards [ha] with x hx
  obtain ⟨N, hN⟩ := hcover (q.1.2.1, x) hx
  apply tendsto_const_nhds.congr'
  apply eventually_atTop.mpr
  refine ⟨N, fun j hj => ?_⟩
  grind

/-- The ambient master is literally the family of terminal measures, with joint measurability
supplied explicitly. -/
def constructionTerminalKernel {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (hJoint : Measurable (fun q : EvolutionQuery Ω γ => terminalMeasure hev q)) :
    MovingFiberKernel Ω γ where
  master := ⟨terminalMeasure hev, hJoint⟩
  terminal_support q := (terminalMeasure_spec hev q).2.1
  mass_le_one q := (terminalMeasure_spec hev q).1

/-- The shift of the transported coordinate of an ambient state, as a homeomorphism. -/
def ambientShiftHomeomorph {n : ℕ} (h : Vec n) :
    EvolutionAmbientState n ≃ₜ EvolutionAmbientState n :=
  (Homeomorph.refl (Vec n)).prodCongr (Homeomorph.addRight h)

/-- The transported-coordinate shift preserves smooth compactly supported terminal data. -/
theorem IsSmoothCompactTerminalDatum.shift {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} (h : Vec n)
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    IsSmoothCompactTerminalDatum Ω γ τ (terminalDatumShift h F) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hF.1.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  · exact hF.2.1.comp_homeomorph (ambientShiftHomeomorph h)
  · intro x hx
    have hx' : ambientShiftHomeomorph h x ∈ tsupport F := by
      have := tsupport_comp_eq_preimage F
        (ambientShiftHomeomorph h)
      rw [← mem_preimage, ← this]
      exact hx
    exact ⟨(hF.2.2 hx').1, mem_univ _⟩

/-- The preimage of the terminal fiber under the ambient shift is the terminal fiber. -/
theorem preimage_ambientShift_evolutionStateSet {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ} (h : Vec n) :
    evolutionAmbientStateShift h ⁻¹' evolutionStateSet Ω γ τ = evolutionStateSet Ω γ τ := by
  rfl

/-- Shift the transported coordinate of a kinetic point by `h`. -/
def kineticVelocityShift {n : ℕ} (h : Vec n) (p : KineticPoint n) : KineticPoint n :=
  ⟨p.time, p.position, p.velocity + h⟩

/-- The transported forward operator commutes with the transported-coordinate shift when the
coefficient does not depend on that coordinate. -/
theorem transportedForwardOperator_comp_velocityShift {n : ℕ} {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} (hBz : ∀ σ y z z', B σ y z = B σ y z')
    (h : Vec n) (u : KineticPoint n → ℝ) (p : KineticPoint n) :
    transportedForwardOperator B b (fun q => u (kineticVelocityShift h q)) p =
      transportedForwardOperator B b u (kineticVelocityShift h p) := by
  rw [transportedForwardOperator_apply]
  have e3 : kineticVelocityGradient (fun q => u (kineticVelocityShift h q)) p =
      kineticVelocityGradient u (kineticVelocityShift h p) := by
    funext i
    simp [kineticVelocityGradient, classicalGradient_apply]
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := fun v : Vec n => u ⟨p.time, p.position, v⟩)
      (x := p.velocity) h
    exact congrArg (fun L => L (basisVec i)) this
  have e4 : fullKineticCoefficientAt B p = fullKineticCoefficientAt B (kineticVelocityShift h p) :=
    hBz _ _ _ _
  rw [e3, e4]
  rfl

/-- The ambient push-forward of the terminal measure along the shift of the transported coordinate
is the terminal measure of the shifted source. -/
theorem terminalMeasure_shift {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (hBz : ∀ σ y z z', B σ y z = B σ y z')
    (σ τ : ℝ) (hστ : σ ≤ τ) (h : Vec n) (p : EvolutionState Ω γ σ) :
    (terminalMeasure hev (evolutionQueryOfState Ω γ σ τ hστ p)).map (evolutionAmbientStateShift h) =
      terminalMeasure hev (evolutionQueryOfState Ω γ σ τ hστ (evolutionStateShift Ω γ σ h p)) := by
  have hspec := terminalMeasure_spec hev
    (evolutionQueryOfState Ω γ σ τ hστ p)
  have hsh := measurable_ambientShift h
  refine terminalMeasure_eq_of_spec hev
    (evolutionQueryOfState Ω γ σ τ hστ (evolutionStateShift Ω γ σ h p)) _ ?_ ?_ ?_
  · rw [Measure.map_apply hsh MeasurableSet.univ, preimage_univ]
    exact hspec.1
  · show ((terminalMeasure hev (evolutionQueryOfState Ω γ σ τ hστ p)).map (evolutionAmbientStateShift h)).restrict
        (evolutionStateSet Ω γ τ) = _
    rw [Measure.restrict_map hsh (measurableSet_evolutionStateSet_of_isOpen
    (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ)), preimage_ambientShift_evolutionStateSet]
    exact congrArg (fun ν => ν.map (evolutionAmbientStateShift h)) hspec.2.1
  · intro F hF
    rw [integral_map hsh.aemeasurable F.measurable.aestronglyMeasurable]
    -- The terminal point value is invariant under shifting the transported coordinate of both the
    -- source and the datum.
    have terminalValue_shift : terminalValue hev σ τ hστ p (terminalDatumShift h F) (hF.shift h) =
          terminalValue hev σ τ hστ (evolutionStateShift Ω γ σ h p) F hF := by
      obtain ⟨u, hu, hu'⟩ := terminalValue_spec hev σ τ hστ
        (evolutionStateShift Ω γ σ h p) F hF
      -- A shifted classical terminal solution is a classical terminal solution for the shifted datum,
      -- provided the coefficient does not depend on the transported coordinate.
      have velocityShift : IsClassicalTerminalSolution Ω γ B b τ (terminalDatumShift h F)
            (fun p => u (kineticVelocityShift h p)) := by
        obtain ⟨⟨C, hC0, hC⟩, hc, hs, hop, ht, hl⟩ := hu
        refine ⟨⟨C, hC0, fun p hp => hC (kineticVelocityShift h p) hp⟩, ?_, ?_, ?_, ?_, ?_⟩
        · -- The velocity shift of kinetic points is continuous.
          exact hc.comp (KineticPoint.continuous_mk continuous_time continuous_position
              (continuous_velocity.add continuous_const)).continuousOn (fun p hp => hp)
        · exact ContDiffOn.comp
            (g := fun q : ℝ × (Vec n × Vec n) => u ⟨q.1, q.2.1, q.2.2⟩) hs (contDiff_fst.prodMk
              (contDiff_snd.fst.prodMk (contDiff_snd.snd.add contDiff_const))).contDiffOn (fun q hq => hq)
        · intro p hp
          rw [transportedForwardOperator_comp_velocityShift hBz]
          exact hop (kineticVelocityShift h p) hp
        · tauto
        tauto
      rw [terminalValue_eq_of_solution hev σ τ hστ p _
        (hF.shift h) _ (velocityShift), ← hu']
      rfl
    exact (hspec.2.2 (terminalDatumShift h F) (hF.shift h)).trans
      (terminalValue_shift)

/-- The transported-coordinate shift of a fiber state is Borel. -/
theorem measurable_evolutionStateShift' {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} (σ : ℝ) (h : Vec n) :
    Measurable (evolutionStateShift Ω γ σ h) :=
  ((measurable_ambientShift h).comp measurable_subtype_coe).subtype_mk

/-- Pulling back along the fiber inclusion intertwines the ambient and the fiber shift. -/
theorem comap_map_ambientShift {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ} (hU : MeasurableSet (evolutionStateSet Ω γ τ))
    (h : Vec n) (ν : Measure (EvolutionAmbientState n)) :
    Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (ν.map (evolutionAmbientStateShift h)) =
      (Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n) ν).map
        (evolutionStateShift Ω γ τ h) := by
  have he := MeasurableEmbedding.subtype_coe hU
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (measurable_evolutionStateShift' τ h) hA, he.comap_apply, he.comap_apply,
    Measure.map_apply (measurable_ambientShift h) (he.measurableSet_image.2 hA)]
  congr 1
  aesop

/-- Translation covariance for every moving fiber kernel `K` whose master measures are the
terminal measures `μ q`; the master kernel `K₀` is such a kernel by definition. -/
theorem terminalKernel_translation_of_master_eq {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = terminalMeasure hev q)
    (hBz : ∀ σ y z z', B σ y z = B σ y z')
    (σ τ : ℝ) (hστ : σ ≤ τ) (h : Vec n) (p : EvolutionState Ω γ σ) :
    Measure.map (evolutionStateShift Ω γ τ h)
      (K.fiberKernel (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) σ τ hστ p) =
    K.fiberKernel (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ)
      σ τ hστ (evolutionStateShift Ω γ σ h p) := by
  rw [MovingFiberKernel.fiberKernel_apply, MovingFiberKernel.fiberKernel_apply, hK, hK]
  -- Translation covariance at the level of the fixed-time fiber kernel `κ`: the pushforward of `κ σ
  -- τ p` under the transported-coordinate shift is `κ σ τ` of the shifted source.
  show Measure.map (evolutionStateShift Ω γ τ h) (terminalFiberKernel hev σ τ hστ p) =
      terminalFiberKernel hev σ τ hστ (evolutionStateShift Ω γ σ h p)
  rw [terminalFiberKernel_apply, terminalFiberKernel_apply,
    ← terminalMeasure_shift hev hBz σ τ hστ h p,
    comap_map_ambientShift (measurableSet_evolutionStateSet_of_isOpen
    (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ))]

/-- The fiber identification follows from the identical map/comap constructions. -/
theorem constructionTerminalKernel_fiber_eq {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (hJoint : Measurable (fun q : EvolutionQuery Ω γ => terminalMeasure hev q))
    (σ τ : ℝ) (hστ : σ ≤ τ) :
    (constructionTerminalKernel hev hJoint).fiberKernel
      (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) σ τ hστ = terminalFiberKernel hev σ τ hστ := by
  apply ProbabilityTheory.Kernel.ext
  intro p
  rw [MovingFiberKernel.fiberKernel_apply, terminalFiberKernel_apply]
  rfl

/-- The scalar marginal kernel has mass at most one. -/
theorem parabolicMarginalKernel_univ_le_one {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (σ τ : ℝ) (hστ : σ ≤ τ)
    (y : EvolutionPosition Ω γ σ) : parabolicMarginalKernel K hΩ σ τ hστ y univ ≤ 1 := by
  rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ τ),
    Measure.map_apply (MovingFiberKernel.measurable_firstPosition Ω γ τ) MeasurableSet.univ,
    preimage_univ]
  exact K.fiberKernel_mass_le_one hΩ σ τ hστ _

/-- The scalar marginal kernel is a finite kernel. -/
theorem isFiniteKernel_parabolicMarginalKernel {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (σ τ : ℝ) (hστ : σ ≤ τ) :
    ProbabilityTheory.IsFiniteKernel (parabolicMarginalKernel K hΩ σ τ hστ) :=
  ⟨⟨1, ENNReal.one_lt_top, parabolicMarginalKernel_univ_le_one K hΩ σ τ hστ⟩⟩

/-- The integral of a bounded Borel function against the scalar marginal kernel, as a bounded
Borel function of the source position. -/
def marginalIntegralDatum {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (σ τ : ℝ) (hστ : σ ≤ τ) (f : BoundedBorel (EvolutionPosition Ω γ τ)) :
    BoundedBorel (EvolutionPosition Ω γ σ) :=
  haveI := isFiniteKernel_parabolicMarginalKernel K hΩ σ τ hστ
  ⟨fun y => ∫ y', f y' ∂(parabolicMarginalKernel K hΩ σ τ hστ y),
    (MeasureTheory.StronglyMeasurable.integral_kernel f.measurable.stronglyMeasurable).measurable,
    by
      obtain ⟨C, hC0, hC⟩ := f.exists_bound
      exact ⟨C, hC0, fun y => abs_integral_boundedBorel_le f _
        (parabolicMarginalKernel_univ_le_one K hΩ σ τ hστ y) hC0 hC⟩⟩

/-- The integral operator against the scalar marginal kernel is the unique real-linear
map of bounded Borel functions with the integral formula. -/
theorem exists_unique_marginalIntegralOperator {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (σ τ : ℝ) (hστ : σ ≤ τ) :
    ∃! T : BoundedBorel (EvolutionPosition Ω γ τ) →ₗ[ℝ] BoundedBorel (EvolutionPosition Ω γ σ),
      ∀ f y,
        T f y = ∫ y', f y' ∂(parabolicMarginalKernel K hΩ σ τ hστ y) := by
  let T : BoundedBorel (EvolutionPosition Ω γ τ) →ₗ[ℝ] BoundedBorel (EvolutionPosition Ω γ σ) :=
    { toFun := marginalIntegralDatum K hΩ σ τ hστ
      map_add' := fun f g => BoundedBorel.ext fun y => by
        simp
        have := isFiniteKernel_parabolicMarginalKernel K hΩ σ τ hστ
        exact integral_add (integrable_boundedBorel f _) (integrable_boundedBorel g _)
      map_smul' := fun c f => BoundedBorel.ext fun y => by
        simp
        exact integral_const_mul c _ }
  refine ⟨T, fun f y => rfl, fun T' hT' => ?_⟩
  aesop

/-- The family `Q₀` of scalar marginal integral operators, chosen from the `∃!`
statements `exists_unique_marginalIntegralOperator`. -/
def marginalOperators {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) : ParabolicOperatorFamily Ω γ :=
  fun σ τ hστ => (exists_unique_marginalIntegralOperator K hΩ σ τ hστ).choose

/-- The integral formula for the marginal operators. -/
theorem marginalOperators_apply {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (σ τ : ℝ) (hστ : σ ≤ τ)
    (f : BoundedBorel (EvolutionPosition Ω γ τ)) (y : EvolutionPosition Ω γ σ) :
    marginalOperators K hΩ σ τ hστ f y =
      ∫ y', f y' ∂(parabolicMarginalKernel K hΩ σ τ hστ y) :=
  (exists_unique_marginalIntegralOperator K hΩ σ τ hστ).choose_spec.1 f y

/-- **Marginal independence** (Proposition 2.1, first clause), for every moving fiber kernel `K`
whose master measures are the terminal measures `μ q`. If `B` does not depend on the transported
coordinate, the zero-`z` pullback of the first marginal equals the first marginal at every
transported coordinate `z` of the source. -/
theorem parabolicMarginalKernel_eq_fiberFirstMarginal_of_master_eq {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = terminalMeasure hev q)
    (hBz : ∀ σ y z z', B σ y z = B σ y z')
    (σ τ : ℝ) (hστ : σ ≤ τ) (y : EvolutionPosition Ω γ σ) (z : Vec n) :
    parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ) σ τ hστ y =
      K.fiberFirstMarginal (measurableSet_of_isAdmissibleEvolutionDomain hev.hΩ)
        σ τ hστ (evolutionStateOfPosition Ω γ σ y z) := by
  have hs : evolutionStateOfPosition Ω γ σ y z =
      evolutionStateShift Ω γ σ z (positionStateZero Ω γ σ y) :=
    Subtype.ext (Prod.ext rfl (zero_add z).symm)
  rw [parabolicMarginalKernel_apply, hs, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ τ),
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ τ),
    ← terminalKernel_translation_of_master_eq hev K hK hBz σ τ hστ z,
    Measure.map_map (MovingFiberKernel.measurable_firstPosition Ω γ τ)
      (measurable_evolutionStateShift' τ z)]
  congr 1

/-- The marginal operators are positive. -/
theorem marginalOperators_nonneg {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (σ τ : ℝ) (hστ : σ ≤ τ)
    (f : BoundedBorel (EvolutionPosition Ω γ τ)) (hf : 0 ≤ f) :
    0 ≤ marginalOperators K hΩ σ τ hστ f := fun y => by
  rw [BoundedBorel.zero_apply, marginalOperators_apply]
  exact integral_nonneg hf

/-- The marginal operators are contractions on the constant one. -/
theorem marginalOperators_one_le {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (σ τ : ℝ) (hστ : σ ≤ τ) :
    marginalOperators K hΩ σ τ hστ 1 ≤
      1 := fun y => by
  rw [marginalOperators_apply]
  simp
  have hmass := parabolicMarginalKernel_univ_le_one K hΩ σ τ hστ y
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp_all)

/-- The lift of a parabolic query to the kinetic query with transported source `0`. -/
def parabolicQueryLift {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} (q : ParabolicEvolutionQuery Ω γ) : EvolutionQuery Ω γ :=
  evolutionQueryOfState Ω γ q.1.1 q.1.2.1 q.property.1
    (positionStateZero Ω γ q.1.1 (parabolicQuerySource q))

/-- Mapping a derived fiber measure back to the ambient state recovers master. -/
theorem MovingFiberKernel.map_fiberKernel_eq_master {n : ℕ}
    {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    Measure.map
        ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (K.fiberKernel hΩ σ τ hστ p) =
      K.master (evolutionQueryOfState Ω γ σ τ hστ p) := by
  rw [MovingFiberKernel.fiberKernel_apply]
  have hmap :
      Measure.map
          ((↑))
          (Measure.comap
            ((↑) : {x : EvolutionAmbientState n //
              x ∈ evolutionStateSet Ω γ τ} → EvolutionAmbientState n)
            (K.master (evolutionQueryOfState Ω γ σ τ hστ p))) =
        (K.master (evolutionQueryOfState Ω γ σ τ hστ p)).restrict
          (evolutionStateSet Ω γ τ) := by
    simpa using
      (MeasurableEmbedding.subtype_coe
        (measurableSet_evolutionStateSet hΩ τ)).map_comap
        (K.master (evolutionQueryOfState Ω γ σ τ hστ p))
  exact hmap.trans
    (K.terminal_support (evolutionQueryOfState Ω γ σ τ hστ p))

/-- Mapping the fixed-time first marginal back gives the master first marginal. -/
theorem MovingFiberKernel.map_fiberFirstMarginal_eq_firstMarginal {n : ℕ}
    {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    Measure.map
        ((↑) : EvolutionPosition Ω γ τ → Vec n)
        (K.fiberFirstMarginal hΩ σ τ hστ p) =
      K.firstMarginal (evolutionQueryOfState Ω γ σ τ hστ p) := by
  rw [MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _
      (measurable_firstPosition Ω γ τ) p]
  calc
    Measure.map Subtype.val
        (Measure.map (firstPosition Ω γ τ)
          (K.fiberKernel hΩ σ τ hστ p)) =
        Measure.map Prod.fst
          (Measure.map ((↑) : EvolutionState Ω γ τ →
            EvolutionAmbientState n) (K.fiberKernel hΩ σ τ hστ p)) := by
      rw [Measure.map_map measurable_subtype_coe
        (measurable_firstPosition Ω γ τ),
        Measure.map_map measurable_fst measurable_subtype_coe]
      rfl
    _ = Measure.map Prod.fst
          (K.master (evolutionQueryOfState Ω γ σ τ hστ p)) := by
      rw [MovingFiberKernel.map_fiberKernel_eq_master K hΩ σ τ hστ p]
    _ = K.firstMarginal (evolutionQueryOfState Ω γ σ τ hστ p) := by
      rfl

/-- The ambient marginal measure is the first marginal of the master measure at the lifted query. -/
theorem parabolicMarginalAmbientMeasure_eq {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (q : ParabolicEvolutionQuery Ω γ) :
    parabolicMarginalAmbientMeasure K hΩ q = K.firstMarginal (parabolicQueryLift q) := by
  rw [parabolicMarginalAmbientMeasure, parabolicMarginalKernel_apply,
    MovingFiberKernel.map_fiberFirstMarginal_eq_firstMarginal]
  rfl

/-- Constrained joint measurability of the ambient marginal measure: the evaluation on
a Borel set is measurable in the parabolic query (no hypothesis on `B`). -/
theorem measurable_parabolicMarginalAmbientMeasure {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (E : Set (Vec n)) (hE : MeasurableSet E) :
    Measurable (fun q =>
      parabolicMarginalAmbientMeasure K hΩ q E) := by
  have h : (fun q => parabolicMarginalAmbientMeasure K hΩ q E) =
      fun q => K.master (parabolicQueryLift q) {p | p.1 ∈ E} := by
    funext q
    rw [parabolicMarginalAmbientMeasure_eq, MovingFiberKernel.firstMarginal_apply _ _ _ hE]
  rw [h]
  -- The parabolic query lift is measurable.
  exact (K.master.measurable_coe (measurable_fst hE)).comp (by
      apply Measurable.subtype_mk
      fun_prop)

theorem hasCompactSupport_zCutoffN (n N : ℕ) : HasCompactSupport (zCutoffN n N) := by
  have hne : ((N : ℝ) + 1)⁻¹ ≠ 0 := by positivity
  exact ((exists_zCutoff n).choose_spec.2.1).comp_homeomorph (Homeomorph.smulOfNeZero _ hne)

theorem classicalGradient_const_eq_zero {n : ℕ} (c : ℝ) (x : Vec n) :
    classicalGradient (fun _ => c) x = 0 := by
  aesop

/-- A classical scalar terminal solution, lifted along `(σ, y, z) ↦ (σ, y)`, is a classical
kinetic terminal solution for the `z`-independent datum, when `B` does not depend on `z`. -/
theorem IsClassicalScalarTerminalSolution.toKinetic {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} {τ : ℝ} {F : BoundedBorel (Vec n)}
    {W : TimeVelocity n → ℝ}
    (hBz : ∀ σ y z z', B σ y z = B σ y z')
    (hW : IsClassicalScalarTerminalSolution Ω γ B τ F W) :
    IsClassicalTerminalSolution Ω γ B b τ (lowerDatum F)
      (fun p => W (p.time, p.position)) := by
  obtain ⟨⟨C, hC0, hC⟩, hcont, hsmooth, hop, hterm, hlat⟩ := hW
  refine ⟨⟨C, hC0, fun p hp => hC _ hp⟩, hcont.comp (continuous_time.prodMk continuous_position).continuousOn (fun p hp => hp), ?_, ?_,
    ?_, ?_⟩
  · exact hsmooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn (fun q hq => hq)
  · intro p hp
    have h0 := hop (p.time, p.position) hp
    have hz : kineticVelocityGradient (fun p : KineticPoint n => W (p.time, p.position)) p = 0 :=
      classicalGradient_const_eq_zero (W (p.time, p.position)) p.velocity
    have hv1 : vecDot (b p.position) 0 = 0 := by simp [vecDot]
    have hv2 : ∀ g ,
        vecDot ((0 : ℝ → Vec n → Vec n) p.time p.position) g = 0 := by
      intro g
      simp [vecDot]
    rw [transportedForwardOperator_apply, hz, hv1, fullKineticCoefficientAt_apply,
      hBz p.time p.position p.velocity 0, add_zero]
    rwa [scalarParabolicOperator_apply, hv2, add_zero] at h0
  · tauto
  tauto

/-- A classical kinetic terminal solution of the `z`-independent datum which does not depend on
`z` on the past closed cylinder restricts, at `z = 0`, to a classical scalar terminal solution. -/
theorem IsClassicalTerminalSolution.toScalar {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} {τ : ℝ} {F : BoundedBorel (Vec n)}
    {V : KineticPoint n → ℝ}
    (hV : IsClassicalTerminalSolution Ω γ B b τ (lowerDatum F) V)
    (hz : ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, V p = V ⟨p.time, p.position, 0⟩) :
    IsClassicalScalarTerminalSolution Ω γ B τ F
      (fun q => V ⟨q.1, q.2, 0⟩) := by
  obtain ⟨⟨C, hC0, hC⟩, hcont, hsmooth, hop, hterm, hlat⟩ := hV
  have hin : ∀ q : TimeVelocity n,
      q ∈ scalarPastClosedCylinder Ω γ τ →
        (⟨q.1, q.2, 0⟩ : KineticPoint n) ∈ evolutionPastClosedCylinder Ω γ τ :=
    fun q hq => hq
  refine ⟨⟨C, hC0, fun q hq => hC _ (hin q hq)⟩, hcont.comp ((KineticPoint.homeomorphProd n).symm.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousOn hin, ?_, ?_, ?_, ?_⟩
  · exact hsmooth.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn (fun q hq => hq)
  · intro q hq
    have h0 := hop ⟨q.1, q.2, 0⟩ hq
    have hconst : (fun v => V ⟨q.1, q.2, v⟩) = fun _ => V ⟨q.1, q.2, 0⟩ := by
      funext v
      exact hz ⟨q.1, q.2, v⟩ ⟨hq.1.le, subset_closure hq.2⟩
    have hg : kineticVelocityGradient V ⟨q.1, q.2, 0⟩ = 0 := by
      show classicalGradient (fun v => V ⟨q.1, q.2, v⟩) 0 = 0
      rw [hconst]
      exact classicalGradient_const_eq_zero _ _
    have hv1 : vecDot (b q.2) 0 = 0 := by simp [vecDot]
    have hv2 : ∀ g ,
        vecDot ((0 : ℝ → Vec n → Vec n) q.1 q.2) g = 0 := by
      intro g
      simp [vecDot]
    rw [transportedForwardOperator_apply, hg] at h0
    rw [hv1, add_zero] at h0
    rw [scalarParabolicOperator_apply, hv2, add_zero]
    exact h0
  · tauto
  tauto

/-- Smoothness of `f ∘ e` on `e ⁻¹' Ω` is smoothness of `f` on `Ω` read through the continuous
linear equivalence `evolutionProdCLE n : EvolutionVec n ≃L[ℝ] ℝ × (ℝ^d × ℝ^d)`, i.e. in the
convention of `IsSmoothFullKineticCoefficient`. -/
theorem contDiffOn_comp_evolutionHomeomorph_iff {n : ℕ} {f : KineticPoint n → ℝ}
    {Ω : Set (KineticPoint n)} :
    ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' Ω) ↔
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => f ⟨q.1, q.2.1, q.2.2⟩)
        (KineticPoint.equivProd n '' Ω) := by
  have h1 : (f ∘ evolutionHomeomorph n) =
      (fun q : ℝ × (Vec n × Vec n) => f ⟨q.1, q.2.1, q.2.2⟩) ∘ evolutionProdCLE n :=
    rfl
  have h2 : evolutionHomeomorph n ⁻¹' Ω =
      evolutionProdCLE n ⁻¹' (KineticPoint.equivProd n '' Ω) := by
    aesop
  rw [h1, h2]
  exact (evolutionProdCLE n).contDiffOn_comp_iff

/-- The kinetic-side weak equation for `Lop`: `u` is locally integrable on `Ω ⊆ KineticPoint n` and
`∫_Ω u(z) · Lop^*ψ(e⁻¹ z) dz = ∫_Ω g(z) ψ(e⁻¹ z) dz` for every smooth `ψ` on `ℝ^{1+2d}`
with compact support inside `e ⁻¹' Ω`. -/
def IsKineticWeakTransportedSolution {n : ℕ} (B : FullKineticCoefficient n)
    (b : Vec n → Vec n) (Ω : Set (KineticPoint n)) (u g : KineticPoint n → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
    ∀ ψ , ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ evolutionHomeomorph n ⁻¹' Ω →
      (∫ z in Ω, u z * transportedAdjoint B b ψ ((evolutionHomeomorph n).symm z)) =
        ∫ z in Ω, g z * ψ ((evolutionHomeomorph n).symm z)

/-- The measurable equivalence `ℝ^{1+2d} ≃ᵐ ℝ × (ℝ^d × ℝ^d)` along the packing. -/
def evolutionProdMeasurableEquiv (n : ℕ) : EvolutionVec n ≃ᵐ ℝ × (Vec n × Vec n) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + n + 1) => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin (n + n) => ℝ) finSumFinEquiv).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ))))

/-- Lebesgue measure on `ℝ^{1+2d}` is product Lebesgue measure on `ℝ × (ℝ^d × ℝ^d)`. -/
theorem measurePreserving_evolutionProdMeasurableEquiv {n : ℕ} :
    MeasurePreserving (evolutionProdMeasurableEquiv n) volume volume := (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).trans ((MeasurePreserving.id volume).prod ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv).symm.trans (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ))))

/-- **Measure preservation.**  Lebesgue measure on `ℝ^{1+2d}` is carried by `(σ, v, z) ↦ ⟨σ, v, z⟩`
to the `KineticPoint` volume of `Geometry/KineticPointMeasure.lean`. -/
theorem measurePreserving_evolutionHomeomorph {n : ℕ} :
    MeasurePreserving (evolutionHomeomorph n) volume volume := (measurePreserving_evolutionProdMeasurableEquiv ).trans ((KineticPoint.measurePreserving_equivProd n).symm
    (KineticPoint.homeomorphProd n).toMeasurableEquiv)

/-- The measurable embedding underlying the coordinate bridge. -/
theorem measurableEmbedding_evolutionHomeomorph {n : ℕ} :
    MeasurableEmbedding (evolutionHomeomorph n) :=
  (evolutionMeasurableEquiv n).measurableEmbedding

/-- Change of variables for set integrals along the coordinate bridge. -/
theorem setIntegral_comp_evolutionHomeomorph {n : ℕ} (F : KineticPoint n → ℝ) (Ω : Set (KineticPoint n)) :
    (∫ x in evolutionHomeomorph n ⁻¹' Ω, F (evolutionHomeomorph n x)) = ∫ z in Ω, F z :=
  measurePreserving_evolutionHomeomorph.setIntegral_preimage_emb
    measurableEmbedding_evolutionHomeomorph F Ω

/-- **Weak equations transfer.**  `u ∘ e` is a distributional solution of `L v = g ∘ e` on
`e ⁻¹' Ω` (packed coordinates, test functions on `ℝ^{1+2d}`) iff `u` is locally integrable on
`Ω` for the `KineticPoint` volume and the weak identity holds with the integrals over `Ω` taken
for the `KineticPoint` volume. -/
theorem isDistributionalSolution_comp_iff {n : ℕ}
    (Ladj : (EvolutionVec n → ℝ) → EvolutionVec n → ℝ) (Ω : Set (KineticPoint n))
    (u g : KineticPoint n → ℝ) :
    IsDistributionalSolution Ladj (evolutionHomeomorph n ⁻¹' Ω) (u ∘ evolutionHomeomorph n)
        (g ∘ evolutionHomeomorph n) ↔
      LocallyIntegrableOn u Ω volume ∧
        ∀ ψ , ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ evolutionHomeomorph n ⁻¹' Ω →
          (∫ z in Ω, u z * Ladj ψ ((evolutionHomeomorph n).symm z)) =
            ∫ z in Ω, g z * ψ ((evolutionHomeomorph n).symm z) := by
  unfold IsDistributionalSolution
  -- Local integrability transfers across the coordinate bridge (in both directions).
  have locallyIntegrableOn_comp_evolutionHomeomorph_iff : LocallyIntegrableOn (u ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' Ω) volume ↔
        LocallyIntegrableOn u Ω volume := by
    have hI : ∀ t : Set (KineticPoint n), IntegrableOn (u ∘ evolutionHomeomorph n)
        (evolutionHomeomorph n ⁻¹' t) volume ↔ IntegrableOn u t volume := fun t =>
      (measurePreserving_evolutionHomeomorph ).integrableOn_comp_preimage (measurableEmbedding_evolutionHomeomorph )
    have hmap := (evolutionHomeomorph n).isOpenEmbedding.map_nhdsWithin_preimage_eq Ω
    constructor
    · intro h z hz
      have hz' : (evolutionHomeomorph n).symm z ∈ evolutionHomeomorph n ⁻¹' Ω := by simp_all
      obtain ⟨t, ht, hti⟩ := h _ hz'
      have hpre : evolutionHomeomorph n ⁻¹' ((evolutionHomeomorph n).symm ⁻¹' t) = t := by
        aesop
      refine ⟨(evolutionHomeomorph n).symm ⁻¹' t, ?_, (hI _).1 (by grind)⟩
      have := hmap ((evolutionHomeomorph n).symm z)
      rw [Homeomorph.apply_symm_apply] at this
      rw [← this, Filter.mem_map, hpre]
      exact ht
    · intro h x hx
      obtain ⟨t, ht, hti⟩ := h (evolutionHomeomorph n x) hx
      refine ⟨evolutionHomeomorph n ⁻¹' t, ?_, (hI t).2 hti⟩
      rw [← Filter.mem_map, hmap]
      exact ht
  rw [locallyIntegrableOn_comp_evolutionHomeomorph_iff]
  refine and_congr_right fun _ => forall_congr' fun ψ => imp_congr_right fun _ =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have h1 := setIntegral_comp_evolutionHomeomorph
    (fun z => u z * Ladj ψ ((evolutionHomeomorph n).symm z)) Ω
  have h2 := setIntegral_comp_evolutionHomeomorph
    (fun z => g z * ψ ((evolutionHomeomorph n).symm z)) Ω
  simp_all

theorem isWeakTransportedSolution_comp_iff {n : ℕ} (B : FullKineticCoefficient n)
    (b : Vec n → Vec n) (Ω : Set (KineticPoint n)) (u g : KineticPoint n → ℝ) :
    IsWeakTransportedSolution B b (evolutionHomeomorph n ⁻¹' Ω) (u ∘ evolutionHomeomorph n)
        (g ∘ evolutionHomeomorph n) ↔ IsKineticWeakTransportedSolution B b Ω u g :=
  isDistributionalSolution_comp_iff (transportedAdjoint B b) Ω u g

/-- Almost-everywhere equality transfers across the coordinate bridge. -/
theorem ae_eq_comp_evolutionHomeomorph_iff {n : ℕ} {f g : KineticPoint n → ℝ}
    {Ω : Set (KineticPoint n)} :
    (f ∘ evolutionHomeomorph n) =ᵐ[volume.restrict (evolutionHomeomorph n ⁻¹' Ω)]
        (g ∘ evolutionHomeomorph n) ↔ f =ᵐ[volume.restrict Ω] g := by
  rw [← ((measurePreserving_evolutionHomeomorph ).restrict_preimage_emb
    measurableEmbedding_evolutionHomeomorph Ω).map_eq, Filter.EventuallyEq, Filter.EventuallyEq,
    measurableEmbedding_evolutionHomeomorph.ae_map_iff]
  rfl

/-- **Smooth representative** (Proposition 2.1, Hörmander part).  Assuming the Hörmander
theorem `hH`, a locally integrable distributional solution `u` of `Lop u = 0` for the transported
operator on an open `U ⊆ KineticPoint n` has a representative `v`, smooth in packed coordinates
on the preimage of `U`, with `u = v` almost everywhere on `U`. The bracket check uses `0 < m` and
unit-direction drift coercivity. -/
theorem exists_smooth_kinetic_representative {n : ℕ} {lam Lam m : ℝ}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hlam : 0 < lam)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
    (hm : 0 < m) (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    (U : Set (KineticPoint n)) (hU : IsOpen U) (u : KineticPoint n → ℝ)
    (hu : IsKineticWeakTransportedSolution B b U u (fun _ => 0)) :
    ∃ v : KineticPoint n → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' U) ∧
        u =ᵐ[volume.restrict U] v := by
  obtain ⟨hX, hspan⟩ :=
    hormander_hypotheses_transportedFields hlam hB_smooth hB_ell hb_smooth hm hb_coercive
      (evolutionHomeomorph n ⁻¹' U)
  -- **Kinetic weak equation ⇒ Hörmander weak equation (`ε = 0`).**  A kinetic distributional
  -- solution of `Lop u = g` on `Ω ⊆ KineticPoint n`, with `g ∘ e` smooth on `e ⁻¹' Ω`, gives the
  -- carrier `HasWeakHormanderEquation` for `u ∘ e` on `e ⁻¹' Ω`.
  have hEq := hasWeakHormanderEquation_transportedFields hlam hB_smooth hB_ell hb_smooth
      ((isWeakTransportedSolution_comp_iff B b U u (fun x => 0)).2 hu) (contDiffOn_const (c := (0 : ℝ)))
  -- **Conclusion transfer.**  A smooth representative of `u ∘ e` on `e ⁻¹' Ω` (the conclusion of
  -- the Hörmander theorem on the packed space) yields a representative `f ∘ e.symm` of `u` on `Ω`
  -- that is smooth in packed coordinates and equals `u` almost everywhere on `Ω`.
  obtain ⟨f, hf, hae⟩ := (exists_smooth_aeRepresentative_of_hormander_aux ((Homeomorph.continuous (evolutionHomeomorph n)).isOpen_preimage U hU) (transportedFields B b) (fun x => 0) ((fun x => 0) ∘ ⇑(evolutionHomeomorph n)) (u ∘ ⇑(evolutionHomeomorph n)) hX hspan contDiffOn_const hEq)
  refine ⟨f ∘ (evolutionHomeomorph n).symm, ?_, ?_⟩
  · simpa [Function.comp_def] using hf
  · rw [← ae_eq_comp_evolutionHomeomorph_iff]
    simpa [Function.comp_def] using hae

/-- Identification of a continuous candidate with a smooth representative: two functions that
are continuous in packed coordinates on the preimage of an open `U` and agree almost everywhere
on `U` agree at every point of `U`. -/
theorem eqOn_of_ae_eq_of_continuousOn_kinetic {n : ℕ} {U : Set (KineticPoint n)} (hU : IsOpen U)
    {v w : KineticPoint n → ℝ}
    (hv : ContinuousOn (v ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' U))
    (hw : ContinuousOn (w ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' U))
    (hae : v =ᵐ[volume.restrict U] w) : EqOn v w U := by
  intro x hx
  have := (Measure.eqOn_open_of_ae_eq (ae_eq_comp_evolutionHomeomorph_iff.2 hae)
    ((evolutionHomeomorph n).continuous.isOpen_preimage U hU) hv hw) (show (evolutionHomeomorph n).symm x ∈ evolutionHomeomorph n ⁻¹' U by simp_all)
  simpa using this

theorem zCutoff_eq_one (n : ℕ) {z : Vec n} (hz : ‖z‖ ≤ 1) : zCutoff n z = 1 :=
  (exists_zCutoff n).choose_spec.2.2.2 z hz

theorem zCutoffN_eq_one {n N : ℕ} {z : Vec n} (hz : ‖z‖ ≤ N + 1) :
    zCutoffN n N z = 1 := by
  apply zCutoff_eq_one
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **Growth tail comparison** (Proposition 2.1, `ε = 0`).  There is a constant `C`
depending only on `Λ`, `b 0` and `L_b` such that, for classical terminal solutions `u₁, u₂` whose
terminal data satisfy `F₁ - F₂ ≤ c (1 + |y|² + |z|²)` over the closed fiber, one has
`u₁ - u₂ ≤ c Φ_τ` on the whole past closed cylinder, `Φ_τ = e^{C(τ-σ)}(1 + |y|² + |z|²)`. -/
theorem classical_sub_le_growthBarrier {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ}
    {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b) :
    ∃ C , ∀ τ F₁ F₂
      u₁ u₂ c, 0 ≤ c →
      IsClassicalTerminalSolution Ω γ B b τ F₁ u₁ →
      IsClassicalTerminalSolution Ω γ B b τ F₂ u₂ →
      (∀ x , x.1 ∈ closure (movingDomain Ω γ τ) →
        F₁ x - F₂ x ≤ c * (1 + vecNormSq x.1 + vecNormSq x.2)) →
      ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, u₁ p - u₂ p ≤ c * growthBarrier C τ p := by
  obtain ⟨C, hC0, hCΦ⟩ : ∃ C , 0 ≤ C ∧ ∀ ε , 0 ≤ ε → ε ≤ 1 → ∀ T p,
        viscousTransportedOperator B b ε (growthBarrier C T) p ≤ -growthBarrier C T p := by
    refine ⟨growthConstant n Lam (vecEuclideanNorm (b 0)) Lb, ?_, ?_⟩
    · unfold growthConstant
      have : 0 ≤ vecEuclideanNorm (b 0) := vecEuclideanNorm_nonneg _
      positivity
    · intro ε _ hε1 T p
      exact viscousTransportedOperator_growthBarrier_le hε1 (fun σ y z => (hB σ y z).2) hb T p
  refine ⟨C, fun τ F₁ F₂ u₁ u₂ c hc h₁ h₂ hF p₀ hp₀ => ?_⟩
  have h₁' := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F₁ u₁).2 h₁
  have h₂' := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F₂ u₂).2 h₂
  have hslab : ∀ a, movingClosedSlab Ω γ a τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hact : ∀ a, movingActiveSlab Ω γ a τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  obtain ⟨C₁, -, hC₁⟩ := h₁'.1
  obtain ⟨C₂, -, hC₂⟩ := h₂'.1
  have hres := growth_comparison
    (u := fun q => u₁ q - u₂ q - c * growthBarrier C τ q) hΩ hγ hlam hB hb le_rfl zero_le_one
    ?_ ?_ ?_ ?_ ?_ ?_ p₀ ⟨le_rfl, hp₀.1, hp₀.2⟩
  · linarith
  · refine ⟨C₁ + C₂, fun p hp => ?_⟩
    have h1 := hC₁ p (hslab _ hp)
    have h2 := hC₂ p (hslab _ hp)
    have h3 := le_abs_self (u₁ p)
    have h4 := neg_abs_le (u₂ p)
    have h5 := mul_nonneg hc (growthBarrier_pos C τ p).le
    linarith
  · exact ((h₁'.2.1.mono (hslab _)).sub (h₂'.2.1.mono (hslab _))).sub
      (continuousOn_const.mul (continuous_growthBarrier C τ).continuousOn)
  · intro p hp
    exact ((h₁'.isSliceRegularAt hΩ hγ (hact _ hp)).sub
      (h₂'.isSliceRegularAt hΩ hγ (hact _ hp))).sub
      ((isSliceRegularAt_growthBarrier C τ p).const_mul c)
  · intro p hp
    have hr₁ := h₁'.isSliceRegularAt hΩ hγ (hact _ hp)
    have hr₂ := h₂'.isSliceRegularAt hΩ hγ (hact _ hp)
    rw [viscousTransportedOperator_sub (hr₁.sub hr₂) ((isSliceRegularAt_growthBarrier C τ p).const_mul c), viscousTransportedOperator_sub hr₁ hr₂,
      viscousTransportedOperator_const_mul c (isSliceRegularAt_growthBarrier C τ p),
      h₁'.2.2.2.1 p (hact _ hp), h₂'.2.2.2.1 p (hact _ hp)]
    have hΦ := hCΦ 0 le_rfl zero_le_one τ p
    have hΦpos := growthBarrier_pos C τ p
    nlinarith
  · intro p hp hpT
    have hterm : p ∈ evolutionTerminalClosure Ω γ τ := ⟨hpT, hpT ▸ hp.2.2⟩
    have hF' := hF (p.position, p.velocity) hterm.2
    have e1 := h₁'.2.2.2.2.1 p hterm
    have e2 := h₂'.2.2.2.2.1 p hterm
    have hΦτ : growthBarrier C τ p = 1 + vecNormSq p.position + vecNormSq p.velocity := by
      unfold growthBarrier radialSq
      rw [hpT]
      simp
      ring
    nlinarith
  · intro p hp hfr
    have hlat : p ∈ evolutionLateralFrontier Ω γ τ := ⟨hp.2.1, hfr⟩
    show u₁ p - u₂ p - c * growthBarrier C τ p ≤ 0
    rw [h₁'.2.2.2.2.2 p hlat, h₂'.2.2.2.2.2 p hlat]
    have h5 := mul_nonneg hc (growthBarrier_pos C τ p).le
    linarith

/-- The exact product-coordinate interior is the image of the kinetic interior. -/
theorem evolutionPastInteriorRaw_eq_image {n : ℕ} (Ω : Set (Vec n))
    (γ : ℝ → Vec n) (τ : ℝ) :
    evolutionPastInteriorRaw Ω γ τ =
      KineticPoint.equivProd n '' evolutionPastOpenCylinder Ω γ τ := by
  aesop

/-- The past kinetic interior is open for an open domain and a continuous curve. -/
theorem isOpen_evolutionPastOpenCylinder {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) (τ : ℝ) :
    IsOpen (evolutionPastOpenCylinder Ω γ τ) := (isOpen_evolutionPastInteriorRaw hΩ hγ τ).preimage
    (KineticPoint.homeomorphProd n).continuous

end KineticAleksandrovChallenge
