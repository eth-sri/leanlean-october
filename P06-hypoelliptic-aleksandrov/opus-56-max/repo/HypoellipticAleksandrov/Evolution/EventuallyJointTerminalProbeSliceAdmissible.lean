module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import HypoellipticAleksandrov.Evolution.TerminalValue
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Topology.Algebra.Support
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Order.Floor.Ring
public import HypoellipticAleksandrov.Holder.NearFull
public import HypoellipticAleksandrov.Holder.CenteredCylinderEventuallySubsetOpen
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Evolution.GaussianProfilePositionDeriv
public import HypoellipticAleksandrov.Evolution.MeasurableMeasureFamilyOfSmoothTests
public import HypoellipticAleksandrov.Evolution.MeasurableOfIntegralMeasurable

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped CompactlySupported ENNReal NNReal Topology ContDiff ProbabilityTheory MatrixOrder BigOperators

namespace KineticAleksandrovChallenge

/-- A compactly supported continuous scalar probe regarded as bounded Borel data. -/
def compactProbeDatum {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : C_c(X, ℝ)) : BoundedBorel X :=
  ⟨f, f.continuous.measurable, ⟨‖f.toBoundedContinuousFunction‖, norm_nonneg _, fun x => by
    simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x⟩⟩

open Function in
/-- Accumulate cutoffs using the smooth union operation `a + (1-a)b`. -/
def accumulatedCutoffs {E : Type*} (χ : ℕ → E → ℝ) : ℕ → E → ℝ
  | 0 => χ 0
  | j + 1 => fun x => accumulatedCutoffs χ j x + (1 - accumulatedCutoffs χ j x) * χ (j + 1) x

open Function in
/-- Accumulated cutoffs take values in `[0,1]` when all their inputs do. -/
theorem accumulatedCutoffs_bounds {E : Type*} (χ : ℕ → E → ℝ)
    (hχ : ∀ j x, 0 ≤ χ j x ∧ χ j x ≤ 1) :
    ∀ j x, 0 ≤ accumulatedCutoffs χ j x ∧ accumulatedCutoffs χ j x ≤ 1 := by
  intro j
  induction j with
  | zero => exact hχ 0
  | succ j ih =>
    intro x
    have ha := ih x
    have hb := hχ (j + 1) x
    have hprod := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
    have hnon := mul_nonneg (sub_nonneg.mpr ha.2) hb.1
    dsimp only [accumulatedCutoffs]
    grind

open Function in
/-- Accumulated cutoffs increase pointwise. -/
theorem monotone_accumulatedCutoffs {E : Type*} (χ : ℕ → E → ℝ)
    (hχ : ∀ j x, 0 ≤ χ j x ∧ χ j x ≤ 1) (x : E) :
    Monotone (fun j => accumulatedCutoffs χ j x) := by
  apply monotone_nat_of_le_succ
  intro j
  exact le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr (accumulatedCutoffs_bounds χ hχ j x).2) (hχ (j + 1) x).1)

open Function in
/-- Accumulation preserves smoothness, compact support and an interior support condition. -/
theorem accumulatedCutoffs_regular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (χ : ℕ → E → ℝ)
    (hχ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (χ j) ∧ HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ U) :
    ∀ j, ContDiff ℝ (⊤ : ℕ∞) (accumulatedCutoffs χ j) ∧
      HasCompactSupport (accumulatedCutoffs χ j) ∧ tsupport (accumulatedCutoffs χ j) ⊆ U := by
  intro j
  induction j with
  | zero => exact hχ 0
  | succ j ih =>
    exact ⟨ih.1.add ((contDiff_const.sub ih.1).mul (hχ (j + 1)).1),
      ih.2.1.add (hχ (j + 1)).2.1.mul_left, (tsupport_add _ _).trans (union_subset ih.2.2
      (tsupport_mul_subset_right.trans (hχ (j + 1)).2.2))⟩

open Function in
/-- Every open finite-dimensional real set has increasing smooth compact interior cutoffs,
eventually identically one at each of its points. -/
theorem exists_increasing_smooth_interior_cutoffs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) :
    ∃ χ : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (χ j) ∧ HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ U) ∧
      (∀ j x, 0 ≤ χ j x ∧ χ j x ≤ 1) ∧ (∀ x, Monotone (fun j => χ j x)) ∧
      ∀ x ∈ U, ∃ N , ∀ j, N ≤ j → χ j x = 1 := by
  have := hU.locallyCompactSpace
  have : SigmaCompactSpace U := inferInstance
  let K (j : ℕ) := Subtype.val '' compactCovering U j
  have hK (j : ℕ) :=
    (isCompact_compactCovering U j).image continuous_subtype_val
  have hKU (j : ℕ) : K j ⊆ U := fun x hx => by
    grind
  choose χ hs hc ht hb h1 using
    (fun j => exists_smooth_bump_of_isCompact_subset_isOpen (hK j) hU (hKU j))
  refine ⟨accumulatedCutoffs χ, accumulatedCutoffs_regular χ
    (fun j => ⟨hs j, hc j, ht j⟩), accumulatedCutoffs_bounds χ hb,
    monotone_accumulatedCutoffs χ hb, ?_⟩
  intro x hx
  obtain ⟨N, hN⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
  refine ⟨N, fun j hj => le_antisymm (accumulatedCutoffs_bounds χ hb j x).2 ?_⟩
  calc
    1 = χ N x := (h1 N x ⟨⟨x, hx⟩, hN, rfl⟩).symm
    _ ≤ _ := (by
        cases N with
        | zero => exact le_rfl
        | succ N =>
          have hp := mul_nonneg (accumulatedCutoffs_bounds χ hb N x).1 (sub_nonneg.mpr (hb (N + 1) x).2)
          dsimp only [accumulatedCutoffs]
          linarith)
    _ ≤ _ := monotone_accumulatedCutoffs χ hb x hj

/-- The time-state set of interior terminal states is open for a continuous motion. -/
theorem isOpen_terminal_state_graph {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) :
    IsOpen {q : ℝ × EvolutionAmbientState n | q.2 ∈ evolutionStateSet Ω γ q.1} := by
  convert hΩ.preimage ((continuous_fst.comp continuous_snd).sub (hγ.comp continuous_fst)) using 1
  ext q
  exact and_iff_left (mem_univ _ ) |>.trans mem_movingDomain_iff

/-- The integer index of the upper mesh approximation of a terminal time. -/
def terminalTimeMeshIndex (j : ℕ) (τ : ℝ) : ℤ := Int.ceil (τ * ((j : ℝ) + 1))

/-- The upper mesh approximation, with mesh size `1 / (j + 1)`. -/
def terminalTimeMesh (j : ℕ) (τ : ℝ) : ℝ :=
  (terminalTimeMeshIndex j τ : ℝ) / ((j : ℝ) + 1)

/-- The mesh index is Borel measurable. -/
theorem measurable_terminalTimeMeshIndex (j : ℕ) : Measurable (terminalTimeMeshIndex j) :=
  Int.measurable_ceil.comp (measurable_id.mul_const _)

/-- Every upper mesh approximation is at least the original time. -/
theorem le_terminalTimeMesh (j : ℕ) (τ : ℝ) : τ ≤ terminalTimeMesh j τ := by
  rw [terminalTimeMesh, le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)]
  exact Int.le_ceil _

/-- Upper mesh times tend to their original terminal time. -/
theorem tendsto_terminalTimeMesh (τ : ℝ) :
    Tendsto (fun j => terminalTimeMesh j τ) atTop (𝓝 τ) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm (j : ℕ) : ‖terminalTimeMesh j τ - τ‖ = terminalTimeMesh j τ - τ :=
    Real.norm_of_nonneg (sub_nonneg.mpr (le_terminalTimeMesh j τ))
  simp only [hnorm]
  -- The upper mesh error is at most the mesh size.
  exact squeeze_zero (fun j => sub_nonneg.mpr (le_terminalTimeMesh j τ))
    (fun j => by
        have hh := Int.ceil_lt_add_one (τ * ((j : ℝ) + 1))
        dsimp only [terminalTimeMesh, terminalTimeMeshIndex]
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)]
        field_simp
        linarith only [hh]) tendsto_one_div_add_atTop_nhds_zero_nat

/-- The integral of a fixed probe at admissible terminal times, and zero at the other times. -/
def validTerminalProbeIntegral (n : ℕ) (Ω : Set (Vec n)) (γ : ℝ → Vec n)
    (μ : EvolutionQuery Ω γ → Measure (EvolutionAmbientState n))
    (F : BoundedBorel (EvolutionAmbientState n)) (q : EvolutionQuery Ω γ) : ℝ := by
  classical
  exact if IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F then ∫ x, F x ∂(μ q) else 0

open Function in
/-- Restrict a bounded Borel time-state probe to a terminal time. -/
def jointTerminalProbeSlice {n : ℕ}
    (Φ : BoundedBorel (ℝ × EvolutionAmbientState n)) (τ : ℝ) :
    BoundedBorel (EvolutionAmbientState n) :=
  ⟨fun x => Φ (τ, x), Φ.measurable.comp (measurable_const.prodMk measurable_id), by
    obtain ⟨C, hC0, hC⟩ := Φ.exists_bound
    exact ⟨C, hC0, fun x => hC (τ, x)⟩⟩

open Function in
/-- Every slice of a smooth compact time-state probe is smooth and compactly supported. -/
theorem jointTerminalProbeSlice_regular {n : ℕ}
    (Φ : BoundedBorel (ℝ × EvolutionAmbientState n))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hc : HasCompactSupport Φ) (τ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (jointTerminalProbeSlice Φ τ) ∧
      HasCompactSupport (jointTerminalProbeSlice Φ τ) := by
  refine ⟨hΦ.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  apply HasCompactSupport.intro (hc.image continuous_snd)
  intro x hx
  apply notMem_support.mp
  intro hnon
  exact hx ⟨(τ, x), subset_closure hnon, rfl⟩

/-- Evaluating a countable measurable family at a measurable index is measurable. -/
theorem measurable_countable_lookup {X : Type*} [MeasurableSpace X]
    (I : X → ℤ) (v : ℤ → X → ℝ) (hv : ∀ k, Measurable (v k)) (hI : Measurable I) :
    Measurable (fun x => v (I x) x) := by
  have hLookup : Measurable (fun z : ℤ × X => v z.1 z.2) :=
    measurable_from_prod_countable_right hv
  fun_prop

/-- A compact interior terminal support remains interior for all nearby terminal times. -/
theorem IsCompact.eventually_subset_terminal_state
    {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ)
    {K : Set (EvolutionAmbientState n)} (hK : IsCompact K) {τ : ℝ}
    (hKT : K ⊆ evolutionStateSet Ω γ τ) :
    ∀ᶠ t in 𝓝 τ, K ⊆ evolutionStateSet Ω γ t := by
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  exact (isOpen_terminal_state_graph hΩ hγ).mem_nhds (hKT hx)

/-- The actual kinetic starting point of a valid evolution query. -/
def evolutionQueryPoint {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    (q : EvolutionQuery Ω γ) : KineticPoint n := ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩

/-- A fixed terminal probe solution, extended by zero outside its past closed cylinder.
For a datum not supported in the terminal fiber the auxiliary function is zero. -/
def extendedTerminalProbe (n : ℕ) (Ω : Set (Vec n)) (γ : ℝ → Vec n)
    (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (hEx : ClassicalTerminalExistence Ω γ B b)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)) : KineticPoint n → ℝ := by
  classical
  exact if hF : IsSmoothCompactTerminalDatum Ω γ τ F then
    (evolutionPastClosedCylinder Ω γ τ).indicator (hEx τ F hF).choose
  else 0

/-- Extracting the actual starting point is continuous on the valid query subtype. -/
theorem continuous_evolutionQueryPoint {n : ℕ} {Ω : Set (Vec n)}
    {γ : ℝ → Vec n} : Continuous (@evolutionQueryPoint n Ω γ) := KineticPoint.continuous_mk (continuous_fst.comp continuous_subtype_val)
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

/-- A measurable countable family of functions can be evaluated at a measurable mesh index
and at the actual query point. -/
theorem measurable_mesh_query_lookup {n : ℕ} {Ω : Set (Vec n)}
    {γ : ℝ → Vec n} (j : ℕ) (v : ℤ → KineticPoint n → ℝ)
    (hv : ∀ k, Measurable (v k)) :
    Measurable (fun q : EvolutionQuery Ω γ =>
      v (terminalTimeMeshIndex j q.1.2.1) (evolutionQueryPoint q)) := by
  have hm : Measurable (fun z : ℤ × KineticPoint n => v z.1 z.2) :=
    measurable_from_prod_countable_right hv
  exact hm.comp (((measurable_terminalTimeMeshIndex j).comp
    (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))).prodMk
    continuous_evolutionQueryPoint.measurable)

/-- A compact interior datum remains a valid terminal datum on a whole time window. -/
theorem IsSmoothCompactTerminalDatum.exists_terminal_window
    {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)}
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ δ , 0 < δ ∧ ∀ t , dist t τ < δ →
      IsSmoothCompactTerminalDatum Ω γ t F := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp
    (IsCompact.eventually_subset_terminal_state hΩ hγ hF.2.1 hF.2.2)
  exact ⟨δ, hδ, fun t ht => ⟨hF.1, hF.2.1, hb ht⟩⟩

/-- The time coordinate has `L_ε (σ - T) = 1`. -/
theorem viscousTransportedOperator_time_sub {n : ℕ} (B : FullKineticCoefficient n)
    (b : Vec n → Vec n) (ε T : ℝ) (p : KineticPoint n) :
    viscousTransportedOperator B b ε (fun q => q.time - T) p = 1 := by
  have hh : ∀ x , sliceHessian (fun _ : Vec n => p.time - T) x = 0 := by
    intro x
    have hz : (classicalGradient (fun _ : Vec n => p.time - T)) =
        fun _ => 0 := by
      aesop
    ext i j
    simp only [sliceHessian, hz]
    simp
  have hg : kineticVelocityGradient (fun q => q.time - T) p = 0 := by
    ext i
    simp [kineticVelocityGradient, classicalGradient]
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply]
  have h1 : kineticTimeDerivative (fun q => q.time - T) p = 1 := by
    unfold kineticTimeDerivative
    simp
  have h2 : diffusedHessian (fun q => q.time - T) p = 0 := by
    aesop
  have h3 : kineticVelocityHessian (fun q => q.time - T) p = 0 := by
    aesop
  rw [h1, h2, h3, hg]
  simp [vecDot]

/-- The time coordinate `σ - T` is slice regular everywhere. -/
theorem isSliceRegularAt_time_sub {n : ℕ} (T : ℝ) (p : KineticPoint n) :
    IsSliceRegularAt (fun q => q.time - T) p :=
  ⟨differentiableAt_id.sub_const T,
    (show ContDiffAt ℝ 2 (fun _ : Vec n => p.time - T) p.position from contDiffAt_const),
    (show ContDiffAt ℝ 2 (fun _ : Vec n => p.time - T) p.velocity from contDiffAt_const)⟩

/-- The `σ`-independent extension `F(y, z)` of a smooth terminal datum is slice regular. -/
theorem isSliceRegularAt_terminalDatum {n : ℕ} {F : BoundedBorel (EvolutionAmbientState n)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (p : KineticPoint n) :
    IsSliceRegularAt (fun q : KineticPoint n => F (q.position, q.velocity)) p := by
  have h2 : ContDiff ℝ 2 (F : EvolutionAmbientState n → ℝ) :=
    hF.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  refine ⟨?_, ?_, ?_⟩
  · exact differentiableAt_const (F (p.position, p.velocity))
  · have : ContDiff ℝ 2 (fun y : Vec n => F (y, p.velocity)) :=
      h2.comp (contDiff_id.prodMk contDiff_const)
    exact this.contDiffAt
  · have : ContDiff ℝ 2 (fun z : Vec n => F (p.position, z)) :=
      h2.comp (contDiff_const.prodMk contDiff_id)
    exact this.contDiffAt

/-- Terminal barrier core on a finite slab: if the terminal datum vanishes on the lateral
frontier of the slab `[a, τ]` and `|L_ε F| ≤ M` on the slab, then `|u - F| ≤ (τ - σ) M` there. -/
theorem classical_sub_terminalDatum_le_core_of_slab {n : ℕ} {Ω : Set (Vec n)}
    (hΩ : IsOpen Ω) {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ}
    {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {τ : ℝ} {F : BoundedBorel (EvolutionAmbientState n)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {FB M : ℝ} (hFB : ∀ q, |F q| ≤ FB) {a : ℝ}
    (hM : ∀ p ∈ movingClosedSlab Ω γ a τ,
      |viscousTransportedOperator B b ε (fun q => F (q.position, q.velocity)) p| ≤ M)
    {u : KineticPoint n → ℝ} (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u)
    (hlatF : ∀ p ∈ movingClosedSlab Ω γ a τ,
      p.position ∈ frontier (movingDomain Ω γ p.time) → F (p.position, p.velocity) = 0) :
    ∀ p ∈ movingClosedSlab Ω γ a τ, |u p - F (p.position, p.velocity)| ≤ (τ - p.time) * M := by
  obtain ⟨C₁, -, hC₁⟩ := hu.1
  have hslab : ∀ a, movingClosedSlab Ω γ a τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hact : ∀ a, movingActiveSlab Ω γ a τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  intro p₀ hp₀
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM p₀ hp₀)
  have side : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      s * (u p₀ - F (p₀.position, p₀.velocity)) + M * (p₀.time - τ) ≤ 0 := by
    intro s hs
    have hres := growth_comparison (a := a) (T := τ)
      (u := fun q => s * (u q - F (q.position, q.velocity)) + M * (q.time - τ))
      hΩ hγ hlam hB hb hε0 hε1 ?_ ?_ ?_ ?_ ?_ ?_ p₀ hp₀
    · linarith
    · refine ⟨C₁ + FB, fun p hp => ?_⟩
      have h3 : M * (p.time - τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM0 (by linarith [hp.2.1])
      have h4 := abs_le.mp (hC₁ p (hslab _ hp))
      have h5 := abs_le.mp (hFB (p.position, p.velocity))
      show s * (u p - F (p.position, p.velocity)) + M * (p.time - τ) ≤ C₁ + FB
      rcases hs with rfl | rfl <;> nlinarith
    · exact (((hu.2.1.mono (hslab _)).sub (hF.continuous.comp (continuous_position.prodMk continuous_velocity)).continuousOn).const_smul s).add
        ((continuous_const.mul (continuous_time.sub continuous_const)).continuousOn)
    · intro p hp
      exact ((((hu.isSliceRegularAt hΩ hγ (hact _ hp)).sub (isSliceRegularAt_terminalDatum hF p)).const_mul s).add
        ((isSliceRegularAt_time_sub τ p).const_mul M))
    · intro p hp
      have hr := hu.isSliceRegularAt hΩ hγ (hact _ hp)
      have hF' := isSliceRegularAt_terminalDatum hF p
      have hT := isSliceRegularAt_time_sub (n := n) τ p
      have e1 : viscousTransportedOperator B b ε
          (fun q => s * (u q - F (q.position, q.velocity)) + M * (q.time - τ)) p =
          viscousTransportedOperator B b ε (fun q => s * (u q - F (q.position, q.velocity))) p +
          viscousTransportedOperator B b ε (fun q => M * (q.time - τ)) p :=
        viscousTransportedOperator_add
           ((hr.sub hF').const_mul s) (hT.const_mul M)
      have e2 : viscousTransportedOperator B b ε
          (fun q => s * (u q - F (q.position, q.velocity))) p =
          s * viscousTransportedOperator B b ε (fun q => u q - F (q.position, q.velocity)) p :=
        viscousTransportedOperator_const_mul s (hr.sub hF')
      have e3 := viscousTransportedOperator_sub (B := B) (b := b) (ε := ε) hr hF'
      have e4 : viscousTransportedOperator B b ε (fun q => M * (q.time - τ)) p = M := by
        rw [viscousTransportedOperator_const_mul M hT, viscousTransportedOperator_time_sub]
        ring
      have hop := hu.2.2.2.1 p (hact _ hp)
      have hMp := abs_le.mp (hM p ⟨hp.1, hp.2.1.le, subset_closure hp.2.2⟩)
      grind
    · intro p hp hpT
      have e1 := hu.2.2.2.2.1 p ⟨hpT, hpT ▸ hp.2.2⟩
      grind
    · intro p hp hfr
      show s * (u p - F (p.position, p.velocity)) + M * (p.time - τ) ≤ 0
      rw [hu.2.2.2.2.2 p ⟨hp.2.1, hfr⟩, hlatF p hp hfr]
      have : M * (p.time - τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM0 (by linarith [hp.2.1])
      simpa using this
  have h1 := side 1 (Or.inl rfl)
  have h2 := side (-1) (Or.inr rfl)
  grind

/-- The Hessian of the restriction of `F` along an affine embedding with derivative `J`. -/
theorem sliceHessian_comp_embed {n : ℕ} {F : Vec n × Vec n → ℝ} (hF : ContDiff ℝ 2 F)
    {ι : Vec n → Vec n × Vec n} (hιc : ContDiff ℝ 2 ι)
    {J : Vec n →L[ℝ] Vec n × Vec n} (hι : ∀ x, HasFDerivAt ι J x)
    (x : Vec n) (i j : Fin n) :
    sliceHessian (fun x' => F (ι x')) x i j =
      fderiv ℝ (fderiv ℝ F) (ι x) (J (basisVec i)) (J (basisVec j)) := by
  have hg : ContDiffAt ℝ 2 (fun x' => F (ι x')) x := (hF.comp hιc).contDiffAt
  rw [sliceHessian_apply_eq_sndFDeriv hg]
  have hfd : ∀ x', fderiv ℝ (fun x' => F (ι x')) x' = (fderiv ℝ F (ι x')).comp J := fun x' => (((hF.differentiable (by norm_num)) (ι x')).hasFDerivAt.comp x' (hι x')).fderiv
  rw [← fderiv_clm_apply_const_eval ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) (basisVec j) (basisVec i)]
  have hfun : (fun y => fderiv ℝ (fun x' => F (ι x')) y (basisVec j)) =
      fun y => fderiv ℝ F (ι y) (J (basisVec j)) := by
    grind
  rw [hfun]
  have hF1 :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (ι x))
  have hh : HasFDerivAt (fun w => fderiv ℝ F w (J (basisVec j)))
      (fderiv ℝ (fun w => fderiv ℝ F w (J (basisVec j))) (ι x)) (ι x) :=
    (hF1.clm_apply (differentiableAt_const _)).hasFDerivAt
  have hcomp := hh.comp x (hι x)
  have := hcomp.fderiv
  rw [show (fun y => fderiv ℝ F (ι y) (J (basisVec j))) =
      (fun w => fderiv ℝ F w (J (basisVec j))) ∘ ι from rfl, this]
  simp
  rw [fderiv_clm_apply_const_eval hF1]

/-- Coordinate basis vectors have sup-norm at most one. -/
theorem norm_basisVec_le {n : ℕ} (i : Fin n) : ‖(basisVec i)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  aesop

/-- The embedded basis vector `(e_i, 0)` has norm at most one. -/
theorem norm_inl_basisVec_le {n : ℕ} (i : Fin n) :
    ‖((basisVec i), (0 : Vec n))‖ ≤ 1 := by
  rw [Prod.norm_def]
  exact max_le (norm_basisVec_le i) (by simp)

/-- The derivative of the embedding `y ↦ (y, z)`. -/
theorem hasFDerivAt_embedLeft {n : ℕ} (z y : Vec n) :
    HasFDerivAt (fun y' => (y', z))
      ((ContinuousLinearMap.id ℝ (Vec n)).prod 0) y :=
  (hasFDerivAt_id y).prodMk (hasFDerivAt_const z y)

/-- The embedded basis vector `(0, e_i)` has norm at most one. -/
theorem norm_inr_basisVec_le {n : ℕ} (i : Fin n) :
    ‖((0 : Vec n), (basisVec i))‖ ≤ 1 := by
  rw [Prod.norm_def]
  exact max_le (by simp) (norm_basisVec_le i)

/-- The derivative of the embedding `z ↦ (y, z)`. -/
theorem hasFDerivAt_embedRight {n : ℕ} (y z : Vec n) :
    HasFDerivAt (fun z' => (y, z'))
      ((0 : Vec n →L[ℝ] Vec n).prod (ContinuousLinearMap.id ℝ (Vec n))) z :=
  (hasFDerivAt_const y z).prodMk (hasFDerivAt_id z)

/-- The `z`-gradient is the partial Fréchet derivative. -/
theorem classicalGradient_velocity_eq {n : ℕ} {F : Vec n × Vec n → ℝ}
    (hF : ContDiff ℝ 1 F) (y z : Vec n) (j : Fin n) :
    classicalGradient (fun z' => F (y, z')) z j =
      fderiv ℝ F (y, z) (0, (basisVec j)) := by
  rw [classicalGradient_apply]
  have e : fderiv ℝ (fun z' => F (y, z')) z = (fderiv ℝ F (y, z)).comp
      ((0 : Vec n →L[ℝ] Vec n).prod (ContinuousLinearMap.id ℝ (Vec n))) := ((hF.differentiable (by norm_num) _).hasFDerivAt.comp z (hasFDerivAt_embedRight y z)).fderiv
  simp_all

/-- The `z`-gradient is bounded by the first derivative bound. -/
theorem abs_classicalGradient_velocity_le {n : ℕ} {F : Vec n × Vec n → ℝ}
    (hF : ContDiff ℝ 1 F) {K1 : ℝ} (hK1 : ∀ x, ‖fderiv ℝ F x‖ ≤ K1)
    (y z : Vec n) (j : Fin n) :
    |classicalGradient (fun z' => F (y, z')) z j| ≤ K1 := by
  have h1 := ((hF.differentiable (by norm_num) _).hasFDerivAt.comp z (hasFDerivAt_embedRight y z)).fderiv
  rw [classicalGradient_apply]
  have e : fderiv ℝ (fun z' => F (y, z')) z = (fderiv ℝ F (y, z)).comp
      ((0 : Vec n →L[ℝ] Vec n).prod (ContinuousLinearMap.id ℝ (Vec n))) := h1
  rw [e]
  simp
  have h := (fderiv ℝ F (y, z)).le_opNorm (0, (basisVec j))
  rw [Real.norm_eq_abs] at h
  have h2 := norm_inr_basisVec_le j
  have h3 := hK1 (y, z)
  have h4 : 0 ≤ ‖fderiv ℝ F (y, z)‖ := ContinuousLinearMap.opNorm_nonneg _
  nlinarith

/-- A fixed smooth compact probe has a uniform terminal-time error on every slab
where it vanishes on the lateral frontier. -/
theorem terminalOperators_terminal_time_error {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ M , ∀ q (hτq : τ ≤ q)
      (hFq : IsSmoothCompactTerminalDatum Ω γ q F),
      (∀ z ∈ movingClosedSlab Ω γ τ q,
        z.position ∈ frontier (movingDomain Ω γ z.time) →
          F (z.position, z.velocity) = 0) →
      ∀ σ hστ p,
        |terminalOperators hev σ q (hστ.trans hτq) (terminalStateDatum F) p -
          terminalOperators hev σ τ hστ (terminalStateDatum F) p| ≤ (q - τ) * M := by
  -- (companion paper, A.1).  For a smooth compactly supported terminal datum, the operator
  -- `L_ε F` is bounded uniformly in `p`, in the time, and in `ε ∈ [0, 1]`. This uses only the
  -- everywhere Loewner bound on `B` and the Lipschitz drift, no derivative bound on `B`.
  obtain ⟨M, hM0, hM⟩ : ∃ M , 0 ≤ M ∧ ∀ ε , 0 ≤ ε → ε ≤ 1 → ∀ p ,
        |viscousTransportedOperator B b ε (fun q => F (q.position, q.velocity)) p| ≤ M := by
    -- `M_F = sup_ε ‖L_ε F‖_∞` is finite for a smooth compactly supported `F`, for coefficients
    -- with Loewner bounds and a Lipschitz drift.
    obtain ⟨M, hM⟩ : ∃ M , ∀ ε , 0 ≤ ε → ε ≤ 1 → ∀ p ,
          |viscousTransportedOperator B b ε (fun q => F (q.position, q.velocity)) p| ≤ M := by
      have hF2 :=
        hF.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      have hF1 :=
        hF.1.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
      obtain ⟨K1, hK1⟩ :=
        (hF.1.continuous_fderiv (by simp)).bounded_above_of_compact_support (hF.2.1.fderiv ℝ)
      obtain ⟨K2, hK2⟩ :=
        ((hF.1.fderiv_right (by simp)).continuous_fderiv
          one_ne_zero).bounded_above_of_compact_support ((hF.2.1.fderiv ℝ).fderiv ℝ)
      have hK1nn := (ContinuousLinearMap.opNorm_nonneg _).trans (hK1 0)
      have hK2nn := (ContinuousLinearMap.opNorm_nonneg _).trans (hK2 0)
      obtain ⟨R, hR⟩ := hF.2.1.isCompact.isBounded.exists_norm_le
      set R' := max R 0 with hR'
      set b0 := vecEuclideanNorm (b 0) with hb0
      set Bb := b0 + |L_b| * (Real.sqrt n * R') with hBb
      have hb0nn : 0 ≤ b0 := vecEuclideanNorm_nonneg _
      have hBbnn : 0 ≤ Bb := by positivity
      refine ⟨n ^ 2 * |Lam| * K2 + n * Bb * K1 + n * K2, fun ε hε0 hε1 p => ?_⟩
      set Fe : KineticPoint n → ℝ := fun q => F (q.position, q.velocity) with hFe
      have htime : kineticTimeDerivative Fe p = 0 := by
        unfold kineticTimeDerivative
        simp [hFe]
      have hApsd : (B p.time p.position p.velocity).PosSemidef :=
        posSemidef_of_hasEverywhereLoewnerBounds hev.hlam.le hev.hB_ell _ _ _
      have hAup : (Lam • (1 : Mat n) - B p.time p.position p.velocity).PosSemidef :=
        Matrix.le_iff.mp (hev.hB_ell _ _ _).2
      -- Entries of a matrix with `0 ≤ A ≤ Λ I` are bounded by `Λ`.
      have hAent := fun i j =>
        ((by
            have hsymm := fun k l => by
              simpa using (hApsd.isHermitian.apply l k)
            have hdiag : ∀ k, 0 ≤ (B p.time p.position p.velocity) k k ∧ (B p.time p.position p.velocity) k k ≤ Lam := by
              intro k
              have a0 := hApsd.dotProduct_mulVec_nonneg (basisVec k)
              have a1 := hAup.dotProduct_mulVec_nonneg (basisVec k)
              simp [dotProduct, Matrix.mulVec, Matrix.one_apply] at a0 a1
              constructor <;> linarith
            have hpm : ∀ s , 0 ≤ (B p.time p.position p.velocity) i i + s ^ 2 * (B p.time p.position p.velocity) j j + 2 * s * (B p.time p.position p.velocity) i j := by
              intro s
              have h := hApsd.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j s)
              simp [Matrix.mulVec_add, MulOpposite.smul_eq_mul_unop] at h
              rw [hsymm j i] at h
              nlinarith
            have hii := hdiag i
            have hjj := hdiag j
            rw [abs_le]
            constructor
            · have := hpm 1
              nlinarith
            · have := hpm (-1)
              nlinarith : |(B p.time p.position p.velocity) i j| ≤ Lam)).trans (le_abs_self _)
      have hH : ∀ i j, |diffusedHessian Fe p i j| ≤ K2 := by
        intro i j
        rw [diffusedHessian_eq_sliceHessian]
        -- Entries of the `y`-Hessian are bounded by the second derivative bound.
        have hιc : ContDiff ℝ 2 (fun y' : Vec n => (y', (p.3))) := contDiff_id.prodMk contDiff_const
        rw [sliceHessian_comp_embed hF2 hιc (hasFDerivAt_embedLeft (p.3)) (p.position) i j]
        simp
        have h := (fderiv ℝ (fderiv ℝ (↑F)) ((p.position), (p.3))).le_opNorm₂
          ((basisVec i), 0)
          ((basisVec j), 0)
        rw [Real.norm_eq_abs] at h
        have h1 := norm_inl_basisVec_le i
        have h2 := norm_inl_basisVec_le j
        have h3 := hK2 ((p.position), (p.3))
        have h5 := (ContinuousLinearMap.opNorm_nonneg _).trans h3
        calc _ ≤ _ := h
          _ ≤ K2 * 1 * 1 := by
            gcongr
          _ = K2 := by ring
      have hHz : ∀ i j, |kineticVelocityHessian Fe p i j| ≤ K2 := by
        intro i j
        rw [kineticVelocityHessian_eq_sliceHessian]
        -- Entries of the `z`-Hessian are bounded by the second derivative bound.
        have hιc : ContDiff ℝ 2 (fun z' : Vec n => ((p.2), z')) := contDiff_const.prodMk contDiff_id
        rw [sliceHessian_comp_embed hF2 hιc (hasFDerivAt_embedRight (p.2)) (p.velocity) i j]
        simp
        have h := (fderiv ℝ (fderiv ℝ (↑F)) ((p.2), (p.velocity))).le_opNorm₂
          (0, (basisVec i))
          (0, (basisVec j))
        rw [Real.norm_eq_abs] at h
        have h1 := norm_inr_basisVec_le i
        have h2 := norm_inr_basisVec_le j
        have h3 := hK2 ((p.2), (p.velocity))
        have h5 := (ContinuousLinearMap.opNorm_nonneg _).trans h3
        calc _ ≤ _ := h
          _ ≤ K2 * 1 * 1 := by
            gcongr
          _ = K2 := by ring
      have hc2 : |matrixContraction (B p.time p.position p.velocity) (diffusedHessian Fe p)| ≤
          n ^ 2 * |Lam| * K2 := by
        calc |∑ i, ∑ j, B p.time p.position p.velocity i j * diffusedHessian Fe p i j|
            ≤ ∑ i, |∑ j, B p.time p.position p.velocity i j * diffusedHessian Fe p i j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i , ∑ j , |Lam| * K2 := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
              rw [abs_mul]
              exact mul_le_mul (hAent i j) (hH i j) (abs_nonneg _) (abs_nonneg _)
          _ = n ^ 2 * |Lam| * K2 := by
              simp
              ring
      have hlap : |∑ i, kineticVelocityHessian Fe p i i| ≤ n * K2 := by
        calc |∑ i, kineticVelocityHessian Fe p i i| ≤ ∑ i, |kineticVelocityHessian Fe p i i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i , K2 := Finset.sum_le_sum (fun i _ => hHz i i)
          _ = n * K2 := by simp
      have hdrift : |vecDot (b p.position) (kineticVelocityGradient Fe p)| ≤ n * Bb * K1 := by
        have hg : ∀ j, |kineticVelocityGradient Fe p j| ≤ K1 := abs_classicalGradient_velocity_le hF1 hK1 _ _
        by_cases hmem : (p.position, p.velocity) ∈ tsupport F
        · have hy : ‖p.position‖ ≤ R' := (norm_fst_le _).trans ((hR _ hmem).trans (le_max_left _ _))
          have hyE :=
            (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
              (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _))
          have hbj : ∀ j, |b p.position j| ≤ Bb := by
            intro j
            calc |b p.position j| ≤ vecEuclideanNorm (b p.position) :=
                  abs_apply_le_vecEuclideanNorm _ _
              _ ≤ b0 + |L_b| * vecEuclideanNorm p.position :=
                  vecEuclideanNorm_le_of_lipschitz hev.hb_lipschitz _
              _ ≤ Bb := by
                  rw [hBb]
                  have := mul_le_mul_of_nonneg_left hyE (abs_nonneg L_b)
                  linarith
          calc |∑ j, b p.position j * kineticVelocityGradient Fe p j|
              ≤ ∑ j, |b p.position j * kineticVelocityGradient Fe p j| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j , Bb * K1 := Finset.sum_le_sum (fun j _ => by
                rw [abs_mul]
                exact mul_le_mul (hbj j) (hg j) (abs_nonneg _) hBbnn)
            _ = n * Bb * K1 := by simp; ring
        · have hz : fderiv ℝ F (p.position, p.velocity) = 0 := by
            by_contra hne
            exact hmem (support_fderiv_subset ℝ (Function.mem_support.mpr hne))
          have hg0 : ∀ j, kineticVelocityGradient Fe p j = 0 := by
            intro j
            show classicalGradient (fun z' => F (p.position, z')) p.velocity j = 0
            rw [classicalGradient_velocity_eq hF1, hz]
            simp
          unfold vecDot
          simp only [hg0, mul_zero, Finset.sum_const_zero, abs_zero]
          positivity
      rw [viscousTransportedOperator_apply, transportedForwardOperator_apply, htime]
      simp
      have h1 := abs_le.mp hc2
      have h2 := abs_le.mp hdrift
      have h4 : |ε * ∑ i, kineticVelocityHessian Fe p i i| ≤ n * K2 := by
        rw [abs_mul, abs_of_nonneg hε0]
        have : 0 ≤ n * K2 := by positivity
        calc ε * |∑ i, kineticVelocityHessian Fe p i i| ≤ 1 * (n * K2) :=
              mul_le_mul hε1 hlap (abs_nonneg _) zero_le_one
          _ = n * K2 := one_mul _
      have h5 := abs_le.mp h4
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2]
    refine ⟨max M 0, le_max_right _ _, fun ε hε0 hε1 p => ?_⟩
    grind
  refine ⟨M, ?_⟩
  intro q hτq hFq hlat σ hστ p
  obtain ⟨u, hu, hrep, _⟩ := terminalOperators_classical hev q F hFq
  obtain ⟨C, _, hC⟩ := F.exists_bound
  have herr (x : EvolutionState Ω γ τ) :
      |terminalOperators hev τ q hτq (terminalStateDatum F) x - terminalStateDatum F x| ≤ (q - τ) * M := by
    rw [← hrep τ hτq x]
    exact classical_sub_terminalDatum_le_core_of_slab
      (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ) hev.hγ.1 hev.hlam hev.hB_ell hev.hb_lipschitz
      (le_refl 0) zero_le_one hF.1 hC (fun z _ => hM 0 (le_refl 0) zero_le_one z)
      ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b q F u).2 hu)
      hlat ⟨τ, x.1.1, x.1.2⟩ ⟨le_rfl, hτq, subset_closure x.2.1⟩
  let D := terminalOperators hev τ q hτq (terminalStateDatum F) - terminalStateDatum F
  have heq : terminalOperators hev σ q (hστ.trans hτq) (terminalStateDatum F) p -
      terminalOperators hev σ τ hστ (terminalStateDatum F) p = terminalOperators hev σ τ hστ D p := by
    rw [terminalOperators_comp_smooth hev
      σ τ q hστ hτq F hFq]
    exact (congrArg (fun f => f p)
      ((terminalOperators hev σ τ hστ).map_sub (terminalOperators hev τ q hτq (terminalStateDatum F))
        (terminalStateDatum F))).symm
  rw [heq, terminalOperators_apply]
  exact abs_integral_boundedBorel_le D _
    (terminalFiberKernel_univ_le_one hev σ τ hστ p)
    (mul_nonneg (sub_nonneg.mpr hτq) hM0) herr

/-- A fixed smooth compact test integral, taken as zero when the test is not admissible,
is jointly measurable on the entire valid query space. -/
theorem measurable_valid_terminal_probe {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hFs : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    Measurable (validTerminalProbeIntegral n Ω γ (terminalMeasure hev) F) := by
  classical
  unfold validTerminalProbeIntegral
  let D : Set (EvolutionQuery Ω γ) :=
    {q | IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F}
  have hs : MeasurableSet D := by
    -- The times at which a fixed compact set is an interior terminal support form an open set.
    have isOpen_terminal_support_times : IsOpen {τ | (tsupport ↑F) ⊆ evolutionStateSet Ω γ τ} := by
      apply isOpen_iff_mem_nhds.mpr
      intro τ hτ
      exact IsCompact.eventually_subset_terminal_state (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ) hev.hγ.1 hFc hτ
    simpa [D, IsSmoothCompactTerminalDatum, hFs, hFc, Set.preimage] using
      (isOpen_terminal_support_times).measurableSet.preimage (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))
  apply measurable_of_restrict_of_restrict_compl hs
  · -- Fixed compact smooth test integrals are jointly measurable on the subtype of queries
    -- where the test datum is supported in the terminal fiber.
    have measurable_terminal_probe_on_admissible_queries : Measurable (fun q : {q : EvolutionQuery Ω γ //
          IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F} => ∫ x, F x ∂(terminalMeasure hev q.1)) := by
      -- The upper-time countable probe approximation is measurable on valid queries.
      apply measurable_of_tendsto_metrizable
        (fun j => ((by
            -- The auxiliary fixed-terminal extension is Borel measurable.
            exact measurable_mesh_query_lookup j
              (fun k => extendedTerminalProbe n Ω γ B b hev.hEx ((k : ℝ) / ((j : ℝ) + 1)) F)
              (fun k => by
                  classical
                  unfold extendedTerminalProbe
                  split_ifs with hF
                  · exact (hev.hEx ((k : ℝ) / ((j : ℝ) + 1)) F hF).choose_spec.1.2.1.measurable_piecewise continuousOn_const ((isClosed_le continuous_time continuous_const).inter
                        (isClosed_setOf_mem_closure_movingDomain hev.hγ.1)).measurableSet
                  · exact measurable_const) : Measurable (fun q : EvolutionQuery Ω γ =>
                extendedTerminalProbe n Ω γ B b hev.hEx
                  (terminalTimeMesh j q.1.2.1) F (evolutionQueryPoint q)))).comp measurable_subtype_coe)
      apply tendsto_pi_nhds.mpr
      intro q
      -- At every query where a fixed smooth compact datum is admissible, its upper-time
      -- measurable probe approximations converge to the terminal measure integral.
      let τ := q.1.1.2.1
      let σ := q.1.1.1
      let p : EvolutionState Ω γ σ := ⟨q.1.1.2.2, q.1.2.2⟩
      obtain ⟨δ, hδ, hwindow⟩ := q.2.exists_terminal_window
        (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ) hev.hγ.1
      obtain ⟨M, herr⟩ := terminalOperators_terminal_time_error hev τ F q.2
      have hevent : ∀ᶠ j in atTop,
          |extendedTerminalProbe n Ω γ B b hev.hEx (terminalTimeMesh j τ) F (evolutionQueryPoint q.1) -
            terminalOperators hev σ τ q.1.2.1 (terminalStateDatum F) p| ≤ (terminalTimeMesh j τ - τ) * M := by
        filter_upwards [((tendsto_terminalTimeMesh τ).eventually (Metric.ball_mem_nhds τ hδ))] with j hj
        have hτj := le_terminalTimeMesh j τ
        have hFj := hwindow (terminalTimeMesh j τ) hj
        have hs : ∀ t ∈ Icc τ (terminalTimeMesh j τ),
            tsupport F ⊆ evolutionStateSet Ω γ t := by
          intro t ht
          have hd : dist t τ ≤ dist (terminalTimeMesh j τ) τ := by
            rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1),
              abs_of_nonneg (sub_nonneg.mpr hτj)]
            exact sub_le_sub_right ht.2 τ
          exact (hwindow t (hd.trans_lt hj)).2.2
        change |extendedTerminalProbe n Ω γ B b hev.hEx (terminalTimeMesh j τ) F
          ⟨σ, p.1.1, p.1.2⟩ - terminalOperators hev σ τ q.1.2.1 (terminalStateDatum F) p| ≤ _
        -- On a valid earlier source the extension is exactly the terminal integral operator.
        have extendedTerminalProbe_eq_operator : extendedTerminalProbe n Ω γ B b hev.hEx (terminalTimeMesh j τ) F
              ⟨σ, p.1.1, p.1.2⟩ = terminalOperators hev σ (terminalTimeMesh j τ) (q.1.2.1.trans hτj) (terminalStateDatum F) p := by
          rw [extendedTerminalProbe, dite_eq_left hFj,
            indicator_of_mem (mk_mem_evolutionPastClosedCylinder (q.1.2.1.trans hτj) p), terminalOperators_apply_smooth]
          exact (terminalValue_eq_of_solution hev
            σ (terminalTimeMesh j τ) (q.1.2.1.trans hτj) p F hFj _ (hev.hEx (terminalTimeMesh j τ) F hFj).choose_spec.1).symm
        rw [extendedTerminalProbe_eq_operator]
        -- If a fixed datum is supported inside every fiber of a slab, it vanishes on each
        -- lateral frontier of that slab.
        exact herr (terminalTimeMesh j τ) hτj hFj
          (by
              intro p hp hfr
              apply Function.notMem_support.mp
              intro hnon
              rw [(isOpen_movingDomain (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ) p.time).frontier_eq] at hfr
              exact hfr.2 (hs p.time ⟨hp.1, hp.2.1⟩ (subset_closure hnon)).1)
          σ q.1.2.1 p
      have hlim : Tendsto (fun j => extendedTerminalProbe n Ω γ B b hev.hEx
          (terminalTimeMesh j τ) F (evolutionQueryPoint q.1)) atTop
          (𝓝 (terminalOperators hev σ τ q.1.2.1 (terminalStateDatum F) p)) := by
        apply tendsto_iff_norm_sub_tendsto_zero.mpr
        simp
        apply squeeze_zero' (Eventually.of_forall fun j => abs_nonneg _) hevent
        simpa using ((tendsto_terminalTimeMesh τ).sub_const τ).mul_const M
      have heq : terminalOperators hev σ τ q.1.2.1 (terminalStateDatum F) p = ∫ x, F x ∂(terminalMeasure hev q.1) := by
        rw [terminalOperators_apply_smooth]
        exact ((terminalMeasure_spec hev q.1).2.2 F q.2).symm
      grind
    convert measurable_terminal_probe_on_admissible_queries using 1
    grind
  · have hf : Dᶜ.domRestrict (fun q =>
        if IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F then ∫ x, F x ∂(terminalMeasure hev q) else 0) =
        (fun _ => 0) := by
      grind
    simp_all

open Function in
/-- Near a fixed terminal time, all neighboring slices of a compact graph-supported
probe are supported inside that fixed terminal fiber. -/
theorem eventually_jointTerminalProbeSlice_admissible {n : ℕ}
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) {γ : ℝ → Vec n}
    (Φ : BoundedBorel (ℝ × EvolutionAmbientState n))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hc : HasCompactSupport Φ)
    (hs : tsupport Φ ⊆ {q |
      q.2 ∈ evolutionStateSet Ω γ q.1}) (τ : ℝ) :
    ∀ᶠ t in 𝓝 τ, IsSmoothCompactTerminalDatum Ω γ τ (jointTerminalProbeSlice Φ t) := by
  let K :=
    tsupport Φ ∩ {z | z.2 ∉ evolutionStateSet Ω γ τ}
  have hnot : τ ∉ Prod.fst '' K := by
    rintro ⟨z, hz, hzt⟩
    grind
  filter_upwards [(((hc.inter_right
    (((isOpen_movingDomain hΩ τ).prod isOpen_univ).isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed.isOpen_compl.mem_nhds hnot)] with t ht
  obtain ⟨hr, hcompact⟩ := jointTerminalProbeSlice_regular Φ hΦ hc t
  refine ⟨hr, hcompact, ?_⟩
  intro x hx
  by_contra hxu
  exact ht ⟨(t, x), ⟨tsupport_comp_subset_preimage Φ (continuous_const.prodMk continuous_id) hx, hxu⟩, rfl⟩

end KineticAleksandrovChallenge
