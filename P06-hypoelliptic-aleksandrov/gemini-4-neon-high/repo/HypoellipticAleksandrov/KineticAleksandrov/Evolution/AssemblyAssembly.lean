module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.MarginalCutoffLimitClassical
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.PastGluingLocality
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TruncationBarriers
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.AssemblyKernel
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Fourier
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.JointQueryBorelProbe
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set
open scoped ProbabilityTheory

section
open Filter
open scoped Topology ENNReal
section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (Vec n)) (γ : ℝ → Vec n)
variable (B : FullKineticCoefficient n) (b : Vec n → Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "S" => terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "μ" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The limit `V` of the cutoff solutions at a point of the open fiber is the integral of the
`z`-independent datum against the terminal measure, and it is invariant under the shift of the
transported coordinate. -/
theorem terminalMeasure_integral_lowerDatum_limit {τ : ℝ}
    (F : BoundedBorel (Vec n)) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, |F x| ≤ C)
    (hF : ParabolicProbe.IsSmoothCompactScalarTerminalDatum Ω γ τ F)
    (u : ℕ → KineticPoint n → ℝ)
    (hu : ∀ N, IsClassicalTerminalSolution Ω γ B b τ (cutoffDatum F N) (u N))
    (σ : ℝ) (hστ : σ ≤ τ) (s : EvolutionState Ω γ σ) (v : ℝ)
    (hv : Tendsto (fun N => u N ⟨σ, s.1.1, s.1.2⟩) atTop (𝓝 v)) :
    v = ∫ x, lowerDatum F x ∂(μ (evolutionQueryOfState Ω γ σ τ hστ s)) := by
  have hspec := terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    (evolutionQueryOfState Ω γ σ τ hστ s)
  have : IsFiniteMeasure (μ (evolutionQueryOfState Ω γ σ τ hστ s)) :=
    ⟨lt_of_le_of_lt hspec.1 ENNReal.one_lt_top⟩
  have heq : ∀ N, u N ⟨σ, s.1.1, s.1.2⟩ =
      ∫ x, cutoffDatum F N x ∂(μ (evolutionQueryOfState Ω γ σ τ hστ s)) := by
    intro N
    rw [hspec.2.2 (cutoffDatum F N) (cutoffDatum_isSmoothCompact hF N)]
    exact (terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ s _
      (cutoffDatum_isSmoothCompact hF N) (u N) (hu N)).symm
  have hlim : Tendsto (fun N => ∫ x, cutoffDatum F N x ∂(μ (evolutionQueryOfState Ω γ σ τ hστ s)))
      atTop (𝓝 (∫ x, lowerDatum F x ∂(μ (evolutionQueryOfState Ω γ σ τ hστ s)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun N => (cutoffDatum F N).measurable.aestronglyMeasurable) (integrable_const C)
      (fun N => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs]
      exact abs_cutoffDatum_le hC hC0 N x
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖x.2‖
      filter_upwards [eventually_ge_atTop N₀] with N hN
      rw [cutoffDatum_apply, lowerDatum_apply,
        zCutoffN_eq_one (by
          have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
          linarith), mul_one]
  exact tendsto_nhds_unique (hv.congr heq) hlim

/-- **Scalar marginal solution** (Proposition 2.1, scalar clause), for
every moving fiber kernel `K` whose master measures are the terminal measures `μ q`.  If `B` does
not depend on the transported coordinate, the canonical marginal integral
`V(σ, y) = ∫ F(y') dK_{σ,τ}` is the unique classical scalar terminal solution with datum
`F` and zero lateral trace.  The Hörmander input `hH` is used for the interior smoothness
of the cutoff limit. -/
theorem exists_classical_terminalMarginal_of_master_eq
    (hH : HormanderHypoellipticityStatement)
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = μ q)
    (hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z')
    (τ : ℝ) (F : BoundedBorel (Vec n))
    (hF : ParabolicProbe.IsSmoothCompactScalarTerminalDatum Ω γ τ F) :
    ∃ V : TimeVelocity n → ℝ,
      ParabolicProbe.IsClassicalScalarTerminalSolution Ω γ B τ F V ∧
      (∀ (σ : ℝ) (hστ : σ ≤ τ) (y : EvolutionPosition Ω γ σ),
        V (σ, y.1) = ∫ y', F y'.1 ∂(parabolicMarginalKernel K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ y)) ∧
      (∀ W : TimeVelocity n → ℝ,
        ParabolicProbe.IsClassicalScalarTerminalSolution Ω γ B τ F W →
          EqOn W V (ParabolicProbe.scalarPastClosedCylinder Ω γ τ)) := by
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩ
  obtain ⟨C, hC0, hC⟩ := F.exists_bound
  have hFN := fun N => cutoffDatum_isSmoothCompact hF N
  choose u hu hub _ using fun N => hEx τ (cutoffDatum F N) (hFN N)
  have hbd : ∀ N, ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u N p| ≤ C :=
    fun N => hub N C hC0 (fun q => abs_cutoffDatum_le hC hC0 N q)
  obtain ⟨V, hVlim, hVcl⟩ := exists_cutoff_limit_classical hH n hn lam Lam m L_b hlam hlamLam hm
    hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive τ F C hC0 hC
    u hu hbd
  have hint : ∀ (σ : ℝ) (hστ : σ ≤ τ) (s : EvolutionState Ω γ σ),
      V ⟨σ, s.1.1, s.1.2⟩ =
        ∫ x, lowerDatum F x ∂(μ (evolutionQueryOfState Ω γ σ τ hστ s)) := fun σ hστ s =>
    terminalMeasure_integral_lowerDatum_limit n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx F C hC0 hC hF u hu
      σ hστ s _ (hVlim _ (mk_mem_evolutionPastClosedCylinder hστ s))
  have hshift : ∀ (σ : ℝ) (hστ : σ ≤ τ) (s : EvolutionState Ω γ σ) (h : Vec n),
      V ⟨σ, s.1.1, s.1.2 + h⟩ = V ⟨σ, s.1.1, s.1.2⟩ := by
    intro σ hστ s h
    have e1 := hint σ hστ (evolutionStateShift Ω γ σ h s)
    have e2 := hint σ hστ s
    rw [← terminalMeasure_shift n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx hBz σ τ hστ h s,
      integral_map (measurable_ambientShift h).aemeasurable
        (lowerDatum F).measurable.aestronglyMeasurable] at e1
    exact e1.trans e2.symm
  have hzind : ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, V p = V ⟨p.time, p.position, 0⟩ := by
    intro p hp
    by_cases hy : p.position ∈ movingDomain Ω γ p.time
    · have := hshift p.time hp.1 ⟨(p.position, 0), ⟨hy, mem_univ _⟩⟩ p.velocity
      simpa using this
    · have hf : p.position ∈ frontier (movingDomain Ω γ p.time) := by
        rw [(isOpen_movingDomain hΩo p.time).frontier_eq]
        exact ⟨hp.2, hy⟩
      rw [hVcl.2.2.2.2.2 p ⟨hp.1, hf⟩, hVcl.2.2.2.2.2 ⟨p.time, p.position, 0⟩ ⟨hp.1, hf⟩]
  refine ⟨fun q => V ⟨q.1, q.2, 0⟩, hVcl.toScalar hzind, ?_, ?_⟩
  · intro σ hστ y
    have e := hint σ hστ (positionStateZero Ω γ σ y)
    have hrhs : ∫ y', F y'.1 ∂(parabolicMarginalKernel K
        (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ y) =
        ∫ x, lowerDatum F x ∂(μ (evolutionQueryOfState Ω γ σ τ hστ
          (positionStateZero Ω γ σ y))) := by
      rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
        ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ τ),
        integral_map (MovingFiberKernel.measurable_firstPosition Ω γ τ).aemeasurable
          (f := fun y' : EvolutionPosition Ω γ τ => (F : Vec n → ℝ) y'.1)
          (F.measurable.comp measurable_subtype_coe).aestronglyMeasurable, ← hK,
        ← MovingFiberKernel.map_fiberKernel_eq_master K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ (positionStateZero Ω γ σ y),
        integral_map measurable_subtype_coe.aemeasurable
          (lowerDatum F).measurable.aestronglyMeasurable]
      rfl
    rwa [hrhs]
  · intro W hW q hq
    have hEq := IsClassicalTerminalSolution.eqOn_of_lam hΩo hγ.1 hlam hB_ell hb_lipschitz
      (hW.toKinetic (b := b) hBz) hVcl
    exact hEq (show (⟨q.1, q.2, 0⟩ : KineticPoint n) ∈ evolutionPastClosedCylinder Ω γ τ from hq)

end EvolutionData
end

section
open scoped ENNReal
section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (Vec n)) (γ : ℝ → Vec n)
variable (B : FullKineticCoefficient n) (b : Vec n → Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "μ" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The fiber kernel of a moving fiber kernel with master measures `μ q` is `κ`. -/
theorem fiberKernel_eq_terminalFiberKernel_of_master_eq
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = μ q) (σ τ : ℝ) (hστ : σ ≤ τ) :
    K.fiberKernel (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ = κ σ τ hστ := by
  refine ProbabilityTheory.Kernel.ext fun p => ?_
  rw [MovingFiberKernel.fiberKernel_apply, hK]
  rfl

/-- Endpoint identity of the fiber kernel for a kernel with master measures `μ q`. -/
theorem hasEndpoint_of_master_eq (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = μ q) :
    K.HasEndpoint (measurableSet_of_isAdmissibleEvolutionDomain hΩ) := fun σ => by
  rw [fiberKernel_eq_terminalFiberKernel_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ
    B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK]
  exact terminalFiberKernel_self n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ

/-- Endpoint identity of the scalar marginal kernel (clause 8). -/
theorem parabolicMarginalKernel_self_of_master_eq
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = μ q) (σ : ℝ) :
    parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ σ le_rfl =
      (ProbabilityTheory.Kernel.id :
        ProbabilityTheory.Kernel (EvolutionPosition Ω γ σ) (EvolutionPosition Ω γ σ)) := by
  refine ProbabilityTheory.Kernel.ext fun y => ?_
  have hE := hasEndpoint_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK σ
  rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ σ), hE,
    ProbabilityTheory.Kernel.id_apply, ProbabilityTheory.Kernel.id_apply]
  exact Measure.map_dirac' (MovingFiberKernel.measurable_firstPosition Ω γ σ)
    (positionStateZero Ω γ σ y)

/-- Chapman-Kolmogorov for the scalar marginal kernels (clause 9), from the Chapman-Kolmogorov
identity `hComp` of the fiber kernel and the marginal independence. -/
theorem parabolicMarginalKernel_comp_of_master_eq
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = μ q)
    (hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z')
    (hComp : K.HasComposition (measurableSet_of_isAdmissibleEvolutionDomain hΩ))
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) :
    parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
        σ τ (hσr.trans hrτ) =
      parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) r τ hrτ ∘ₖ
        parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ r hσr := by
  refine ProbabilityTheory.Kernel.ext fun y => Measure.ext fun s hs => ?_
  have hfirst :=
    MovingFiberKernel.measurable_firstPosition Ω γ
  have hind : ∀ x : EvolutionState Ω γ r,
      parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) r τ hrτ
          (MovingFiberKernel.firstPosition Ω γ r x) =
        K.fiberFirstMarginal (measurableSet_of_isAdmissibleEvolutionDomain hΩ) r τ hrτ x := by
    intro x
    have := parabolicMarginalKernel_eq_fiberFirstMarginal_of_master_eq n hn lam Lam m L_b hlam
      hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive
      hEx K hK hBz r τ hrτ (MovingFiberKernel.firstPosition Ω γ r x) x.1.2
    exact this
  rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ hs]
  rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (hfirst τ), Measure.map_apply (hfirst τ) hs,
    hComp σ r τ hσr hrτ, ProbabilityTheory.Kernel.comp_apply' _ _ _ (hfirst τ hs)]
  have hmeas :=
    (parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
      r τ hrτ).measurable_coe hs
  have hmarg : parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
      σ r hσr y =
      Measure.map (MovingFiberKernel.firstPosition Ω γ r)
        (K.fiberKernel (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ r hσr
          (positionStateZero Ω γ σ y)) := by
    rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
      ProbabilityTheory.Kernel.map_apply _ (hfirst r)]
  rw [hmarg, lintegral_map hmeas (hfirst r)]
  refine lintegral_congr fun x => ?_
  rw [hind x, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (hfirst τ), Measure.map_apply (hfirst τ) hs]

/-- The full parabolic marginal package of the terminal evolution (companion paper,
Proposition 2.1), for every moving fiber kernel `K` whose master measures are the terminal
measures `μ q`, with ONE shared operator family `Q₀ = marginalOperators K`.  The
Chapman-Kolmogorov identity `hComp` of the fiber kernel (Proposition 2.1, composition) is
used for the two Chapman-Kolmogorov clauses; Hörmander enters only through `hH`. -/
theorem terminalMarginal_properties_of_master_eq
    (hH : HormanderHypoellipticityStatement)
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = μ q)
    (hComp : K.HasComposition (measurableSet_of_isAdmissibleEvolutionDomain hΩ)) :
    SectionTwo.HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B K := by
  unfold SectionTwo.HasParabolicMarginalBundle
  intro hBz
  have hCK := parabolicMarginalKernel_comp_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb
    Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK hBz hComp
  have hQ := marginalOperators_apply K (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
  refine ⟨marginalOperators K (measurableSet_of_isAdmissibleEvolutionDomain hΩ), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun σ τ hστ y z =>
      parabolicMarginalKernel_eq_fiberFirstMarginal_of_master_eq n hn lam Lam m L_b hlam hlamLam
        hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K
        hK hBz σ τ hστ y z
  · intro σ
    refine LinearMap.ext fun f => BoundedBorel.ext fun y => ?_
    rw [hQ, parabolicMarginalKernel_self_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb
      Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK,
      ProbabilityTheory.Kernel.id_apply, integral_dirac' _ _ f.measurable.stronglyMeasurable]
    rfl
  · exact fun σ τ hστ f hf =>
      marginalOperators_nonneg K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ f hf
  · exact fun σ τ hστ =>
      marginalOperators_one_le K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ
  · intro σ r τ hσr hrτ
    refine LinearMap.ext fun f => BoundedBorel.ext fun y => ?_
    have h1 := isFiniteKernel_parabolicMarginalKernel K
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ r hσr
    have h2 := isFiniteKernel_parabolicMarginalKernel K
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) r τ hrτ
    rw [LinearMap.comp_apply, hQ, hQ, hCK σ r τ hσr hrτ,
      ProbabilityTheory.Kernel.integral_comp (integrable_boundedBorel f _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y' => ?_)
    exact (hQ r τ hrτ f y').symm
  · exact fun σ τ hστ y f => hQ σ τ hστ f y
  · exact fun E hE => measurable_parabolicMarginalAmbientMeasure K
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) E hE
  · exact fun σ => parabolicMarginalKernel_self_of_master_eq n hn lam Lam m L_b hlam hlamLam hm
      hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK σ
  · exact hCK
  · intro τ F hF
    obtain ⟨V, hV1, hV2, hV3⟩ := exists_classical_terminalMarginal_of_master_eq n hn lam Lam m L_b
      hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz
      hb_coercive hEx hH K hK hBz τ F hF
    exact ⟨V, hV1, fun σ hστ y =>
      (hV2 σ hστ y).trans (hQ σ τ hστ (terminalPositionDatum F) y).symm, hV3⟩

end EvolutionData
end

section
open SectionTwo
section EvolutionData
variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (Vec n)) (γ : ℝ → Vec n)
variable (B : FullKineticCoefficient n) (b : Vec n → Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "μ" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- Assemble every conjunct using one operator and one master-kernel witness.
The premises are the composition identity and the joint measurability of the master kernel;
the marginal package is consumed directly. -/
theorem construction_terminalEvolution_assembly
    (hH : HormanderHypoellipticityStatement)
    (hComp : ∀ σ r τ hσr hrτ,
      P₀ σ τ (hσr.trans hrτ) = (P₀ σ r hσr).comp (P₀ r τ hrτ))
    (hKComp : ∀ σ r τ hσr hrτ,
      κ σ τ (hσr.trans hrτ) = κ r τ hrτ ∘ₖ κ σ r hσr)
    (hJoint : Measurable (fun q : EvolutionQuery Ω γ => μ q)) :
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
        (∀ q : EvolutionQuery Ω γ, K.master q Set.univ ≤ 1) ∧
        (∀ (E : Set (EvolutionAmbientState n))
            (hE : MeasurableSet E),
          let _ := hE
          Measurable (fun q : EvolutionQuery Ω γ => K.master q E)) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
            (p : EvolutionState Ω γ σ),
          K.fiberKernel
            (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
            σ τ hστ p Set.univ ≤ 1) ∧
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
 := by
  let K := constructionTerminalKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx hJoint
  have hK (q : EvolutionQuery Ω γ) : K.master q = μ q := rfl
  have hFiber (σ τ : ℝ) (hστ : σ ≤ τ) :=
    constructionTerminalKernel_fiber_eq n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx hJoint σ τ hστ
  have hComposition : K.HasComposition
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) := by
    intro σ r τ hσr hrτ
    rw [hFiber, hFiber, hFiber]
    exact hKComp σ r τ hσr hrτ
  have hBasic := terminalOperators_basic n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
  refine ⟨P₀, K, ?_, hBasic.1, hBasic.2.1, hBasic.2.2.1, ?_, ?_,
    K.terminal_support, K.mass_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact terminalOperators_classical n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
  · exact hComp
  · intro σ τ hστ p f
    rw [hFiber]
    exact terminalOperators_apply n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ f p
  · exact K.jointlyMeasurable_apply
  · exact K.fiberKernel_mass_le_one (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
  · intro σ
    rw [hFiber]
    exact hBasic.2.2.2 σ
  · exact hComposition
  · exact terminalKernel_translation_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK
  · exact terminalKernel_domain_domination_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb
      Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK
  · exact terminalMarginal_properties_of_master_eq n hn lam Lam m L_b
      hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth
      hb_lipschitz hb_coercive hEx hH K hK hComposition

end EvolutionData
end

end HypoellipticAleksandrov.KineticAleksandrov
