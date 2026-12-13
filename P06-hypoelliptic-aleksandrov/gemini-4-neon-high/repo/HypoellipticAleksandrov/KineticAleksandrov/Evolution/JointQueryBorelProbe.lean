module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.AssemblyKernel
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.DomainDominationComparison
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriersTerminal
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
public import HypoellipticAleksandrov.Geometry.KineticPointMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set

section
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

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The integral operator agrees with the characterized smooth terminal point value. -/
theorem terminalOperators_apply_smooth
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    P₀ σ τ hστ (terminalStateDatum F) p =
      terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
        σ τ hστ p F hF := by
  let q := evolutionQueryOfState Ω γ σ τ hστ p
  rw [terminalOperators_apply, terminalFiberKernel_apply]
  have hc := comap_terminalMeasure_eq_rieszMeasure n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx q
  dsimp only [q, evolutionQueryOfState] at hc
  have hi := congrArg (fun ν : Measure (EvolutionState Ω γ τ) =>
    ∫ x, terminalStateDatum F x ∂ν) hc
  apply hi.trans
  have hmap := terminalMeasure_eq_map_rieszMeasure n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx q
  have hint := (terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q).2.2 F hF
  rw [hmap, (MeasurableEmbedding.subtype_coe
    (measurableSet_evolutionStateSet_of_isOpen
      (isOpen_of_isAdmissibleEvolutionDomain hΩ))).integral_map] at hint
  exact hint

/-- One classical solution represents every evaluation of the operator family. -/
theorem terminalOperators_classical
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ u : KineticPoint n → ℝ,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      (∀ σ hστ (p : EvolutionState Ω γ σ),
        u ⟨σ, p.1.1, p.1.2⟩ = P₀ σ τ hστ (terminalStateDatum F) p) ∧
      (∀ v : KineticPoint n → ℝ,
        IsClassicalTerminalSolution Ω γ B b τ F v →
          EqOn v u (evolutionPastClosedCylinder Ω γ τ)) := by
  obtain ⟨u, hu, _, huniq⟩ := hEx τ F hF
  refine ⟨u, hu, ?_, huniq⟩
  intro σ hστ p
  rw [terminalOperators_apply_smooth]
  exact (terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    σ τ hστ p F hF u hu).symm

end EvolutionData
end

section
open Filter
open scoped Topology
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

local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The terminal integral operators compose on smooth compact terminal data. -/
theorem terminalOperators_comp_smooth
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    P₀ σ τ (hσr.trans hrτ) (terminalStateDatum F) =
      P₀ σ r hσr (P₀ r τ hrτ (terminalStateDatum F)) := by
  have hself (t : ℝ) := (terminalOperators_basic n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx).1 t
  by_cases heq : r = τ
  · subst τ
    rw [hself]
    rfl
  have hrt := lt_of_le_of_ne hrτ heq
  obtain ⟨C, hC0, hCF⟩ := F.exists_bound
  obtain ⟨u, hu, hCu, _⟩ := hEx τ F hF
  have hC := hCu C hC0 hCF
  have hrep (s : ℝ) (hst : s ≤ τ) (p : EvolutionState Ω γ s) :
      P₀ s τ hst (terminalStateDatum F) p = u ⟨s, p.1.1, p.1.2⟩ := by
    rw [terminalOperators_apply_smooth]
    exact terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      s τ hst p F hF u hu
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (j : ℕ) := hu.exists_compact_slice_approximation
    (isOpen_of_isAdmissibleEvolutionDomain hΩ) hrt hC0 hC (hε j)
  choose G hG hGC hGerr using hex
  have hvex (j : ℕ) := hEx r (G j) (hG j)
  choose v hv hvbound hvuniq using hvex
  have herr (j : ℕ) (p : KineticPoint n) (hp : p ∈ evolutionPastClosedCylinder Ω γ r) :
      |u p - v j p| ≤ ε j *
        growthBarrier (growthConstant n Lam (vecEuclideanNorm (b 0)) L_b) r p := by
    apply classical_intermediate_abs_sub_le_growth
      (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 hlam hB_ell hb_lipschitz
      hrτ (hε j).le hu (hv j) ?_ p hp
    intro q hq
    rw [(hv j).2.2.2.2.1 q hq]
    exact hGerr j q hq
  apply BoundedBorel.ext
  intro p
  have hp := mk_mem_evolutionPastClosedCylinder hσr p
  have hvalues : Tendsto (fun j => v j ⟨σ, p.1.1, p.1.2⟩) atTop
      (𝓝 (u ⟨σ, p.1.1, p.1.2⟩)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs, abs_sub_comm]
    apply squeeze_zero (fun j => abs_nonneg _) (fun j => herr j _ hp)
    simpa only [zero_mul] using hεlim.mul_const
      (growthBarrier (growthConstant n Lam (vecEuclideanNorm (b 0)) L_b)
        r (⟨σ, p.1.1, p.1.2⟩ : KineticPoint n))
  have hpoint (x : EvolutionState Ω γ r) :
      Tendsto (fun j => G j x.1) atTop (𝓝 (u ⟨r, x.1.1, x.1.2⟩)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs, abs_sub_comm]
    apply squeeze_zero (fun j => abs_nonneg _)
      (fun j => hGerr j ⟨r, x.1.1, x.1.2⟩ ⟨rfl, subset_closure x.2.1⟩)
    simpa only [zero_mul] using hεlim.mul_const
      (1 + radialSq (⟨r, x.1.1, x.1.2⟩ : KineticPoint n))
  have := isFiniteKernel_terminalFiberKernel n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx σ r hσr
  have hint := tendsto_integral_of_dominated_convergence (μ := κ σ r hσr p)
    (fun _ => C)
    (fun j => ((G j).measurable.comp measurable_subtype_coe).aestronglyMeasurable)
    (integrable_const C)
    (fun j => Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using hGC j x.1)
    (Eventually.of_forall hpoint)
  have hlim : Tendsto (fun j => v j ⟨σ, p.1.1, p.1.2⟩) atTop
      (𝓝 (∫ x : EvolutionState Ω γ r, u ⟨r, x.1.1, x.1.2⟩ ∂(κ σ r hσr p))) := by
    have heval (j : ℕ) : v j ⟨σ, p.1.1, p.1.2⟩ =
        ∫ x : EvolutionState Ω γ r, G j x.1 ∂(κ σ r hσr p) := by
      rw [← terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
        σ r hσr p (G j) (hG j) (v j) (hv j), ← terminalOperators_apply_smooth,
        terminalOperators_apply]
      rfl
    simpa only [heval, Function.comp_apply] using hint
  rw [hrep, terminalOperators_apply]
  have heq := tendsto_nhds_unique hvalues hlim
  exact heq.trans (integral_congr_ae (Eventually.of_forall fun x => (hrep r hrτ x).symm))

end EvolutionData
end

section
open scoped ProbabilityTheory ENNReal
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

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The terminal fiber kernels satisfy pointwise composition. -/
theorem terminalFiberKernel_comp
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) :
    κ σ τ (hσr.trans hrτ) = κ r τ hrτ ∘ₖ κ σ r hσr := by
  have := isFiniteKernel_terminalFiberKernel n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx σ r hσr
  have := isFiniteKernel_terminalFiberKernel n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx r τ hrτ
  apply ProbabilityTheory.Kernel.ext
  intro p
  let q := evolutionQueryOfState Ω γ σ τ (hσr.trans hrτ) p
  let ν := (κ r τ hrτ ∘ₖ κ σ r hσr) p
  let νa := ν.map ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
  have hmass : νa univ ≤ 1 := by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
    change (κ r τ hrτ ∘ₖ κ σ r hσr) p univ ≤ 1
    rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    calc
      (∫⁻ x, κ r τ hrτ x univ ∂(κ σ r hσr p)) ≤ ∫⁻ _x, 1 ∂(κ σ r hσr p) :=
        lintegral_mono fun x => terminalFiberKernel_univ_le_one n hn lam Lam m L_b
          hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
          hb_smooth hb_lipschitz hb_coercive hEx r τ hrτ x
      _ = κ σ r hσr p univ := by rw [lintegral_const, one_mul]
      _ ≤ 1 := terminalFiberKernel_univ_le_one n hn lam Lam m L_b
        hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
        hb_smooth hb_lipschitz hb_coercive hEx σ r hσr p
  have hsupp :=
    map_subtype_val_restrict (measurableSet_evolutionStateSet_of_isOpen
      (isOpen_of_isAdmissibleEvolutionDomain hΩ)) ν
  have hint (F : BoundedBorel (EvolutionAmbientState n))
      (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
      (∫ x, F x ∂νa) = terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
        σ τ (hσr.trans hrτ) p F hF := by
    rw [(MeasurableEmbedding.subtype_coe
      (measurableSet_evolutionStateSet_of_isOpen
        (isOpen_of_isAdmissibleEvolutionDomain hΩ))).integral_map]
    change (∫ x, terminalStateDatum F x ∂((κ r τ hrτ ∘ₖ κ σ r hσr) p)) = _
    rw [ProbabilityTheory.Kernel.integral_comp (integrable_boundedBorel (terminalStateDatum F) _)]
    simp_rw [← terminalOperators_apply]
    have hc := congrArg (fun f : BoundedBorel (EvolutionState Ω γ σ) => f p)
      (terminalOperators_comp_smooth n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
        σ r τ hσr hrτ F hF)
    rw [← hc]
    exact terminalOperators_apply_smooth n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      σ τ (hσr.trans hrτ) p F hF
  have heq := terminalMeasure_eq_of_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    q νa hmass hsupp hint
  have hm := congrArg (Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)) heq
  rw [(MeasurableEmbedding.subtype_coe
    (measurableSet_evolutionStateSet_of_isOpen
      (isOpen_of_isAdmissibleEvolutionDomain hΩ))).comap_map] at hm
  exact hm.symm

/-- The terminal operators compose on every bounded Borel datum. -/
theorem terminalOperators_comp
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) :
    P₀ σ τ (hσr.trans hrτ) = (P₀ σ r hσr).comp (P₀ r τ hrτ) := by
  have := isFiniteKernel_terminalFiberKernel n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx σ r hσr
  have := isFiniteKernel_terminalFiberKernel n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx r τ hrτ
  apply LinearMap.ext
  intro f
  apply BoundedBorel.ext
  intro p
  rw [terminalOperators_apply, terminalFiberKernel_comp n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx σ r τ hσr hrτ,
    ProbabilityTheory.Kernel.integral_comp (integrable_boundedBorel f _)]
  change _ = P₀ σ r hσr (P₀ r τ hrτ f) p
  rw [terminalOperators_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    (terminalOperators_apply n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      r τ hrτ f x).symm)

end EvolutionData
end

section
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

local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- A fixed smooth compact probe has a uniform terminal-time error on every slab
where it vanishes on the lateral frontier. -/
theorem terminalOperators_terminal_time_error
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : ℝ) (hτq : τ ≤ q)
      (hFq : IsSmoothCompactTerminalDatum Ω γ q F),
      (∀ z ∈ movingClosedSlab Ω γ τ q,
        z.position ∈ frontier (movingDomain Ω γ z.time) →
          F (z.position, z.velocity) = 0) →
      ∀ (σ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ),
        |P₀ σ q (hστ.trans hτq) (terminalStateDatum F) p -
          P₀ σ τ hστ (terminalStateDatum F) p| ≤ (q - τ) * M := by
  obtain ⟨M, hM0, hM⟩ := exists_uniform_terminalDatum_operator_bound
    hlam hB_ell hb_lipschitz τ F hF
  refine ⟨M, hM0, ?_⟩
  intro q hτq hFq hlat σ hστ p
  obtain ⟨u, hu, hrep, _⟩ := terminalOperators_classical n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx q F hFq
  obtain ⟨C, _, hC⟩ := F.exists_bound
  have herr (x : EvolutionState Ω γ τ) :
      |P₀ τ q hτq (terminalStateDatum F) x - terminalStateDatum F x| ≤ (q - τ) * M := by
    rw [← hrep τ hτq x]
    exact classical_sub_terminalDatum_le_core_of_slab
      (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 hlam hB_ell hb_lipschitz
      (le_refl 0) zero_le_one hF.1 hC (fun z _ => hM 0 (le_refl 0) zero_le_one z)
      ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b q F u).2 hu)
      hlat ⟨τ, x.1.1, x.1.2⟩ ⟨le_rfl, hτq, subset_closure x.2.1⟩
  let D := P₀ τ q hτq (terminalStateDatum F) - terminalStateDatum F
  have heq : P₀ σ q (hστ.trans hτq) (terminalStateDatum F) p -
      P₀ σ τ hστ (terminalStateDatum F) p = P₀ σ τ hστ D p := by
    rw [terminalOperators_comp_smooth n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      σ τ q hστ hτq F hFq]
    exact (congrArg (fun f : BoundedBorel (EvolutionState Ω γ σ) => f p)
      ((P₀ σ τ hστ).map_sub (P₀ τ q hτq (terminalStateDatum F))
        (terminalStateDatum F))).symm
  rw [heq, terminalOperators_apply]
  exact abs_integral_boundedBorel_le D _
    (terminalFiberKernel_univ_le_one n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p)
    (mul_nonneg (sub_nonneg.mpr hτq) hM0) herr

end EvolutionData
end

section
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


/-- Evaluating a countable measurable family at a measurable index is measurable. -/
theorem measurable_countable_lookup {X : Type*} [MeasurableSpace X]
    (I : X → ℤ) (v : ℤ → X → ℝ) (hv : ∀ k, Measurable (v k)) (hI : Measurable I) :
    Measurable (fun x => v (I x) x) := by
  have hLookup : Measurable (fun z : ℤ × X => v z.1 z.2) :=
    measurable_from_prod_countable_right hv
  exact hLookup.comp (hI.prodMk measurable_id)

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

local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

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

/-- The auxiliary fixed-terminal extension is Borel measurable. -/
theorem measurable_extendedTerminalProbe
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)) :
    Measurable (extendedTerminalProbe n Ω γ B b hEx τ F) := by
  classical
  unfold extendedTerminalProbe
  split_ifs with hF
  · have hu := (hEx τ F hF).choose_spec.1
    have hs : IsClosed (evolutionPastClosedCylinder Ω γ τ) :=
      (isClosed_le continuous_time continuous_const).inter
        (isClosed_setOf_mem_closure_movingDomain hγ.1)
    exact hu.2.1.measurable_piecewise continuousOn_const hs.measurableSet
  · exact measurable_const

/-- On a valid earlier source the extension is exactly the terminal integral operator. -/
theorem extendedTerminalProbe_eq_operator
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    extendedTerminalProbe n Ω γ B b hEx τ F
      ⟨σ, p.1.1, p.1.2⟩ = P₀ σ τ hστ (terminalStateDatum F) p := by
  rw [extendedTerminalProbe, dite_eq_left hF,
    indicator_of_mem (mk_mem_evolutionPastClosedCylinder hστ p), terminalOperators_apply_smooth]
  exact (terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    σ τ hστ p F hF _ (hEx τ F hF).choose_spec.1).symm

/-- The upper-time countable probe approximation is measurable on valid queries. -/
theorem measurable_upper_terminal_probe
    (j : ℕ) (F : BoundedBorel (EvolutionAmbientState n)) :
    Measurable (fun q : EvolutionQuery Ω γ =>
      extendedTerminalProbe n Ω γ B b hEx
        (terminalTimeMesh j q.1.2.1) F (evolutionQueryPoint q)) := by
  exact measurable_mesh_query_lookup j
    (fun k => extendedTerminalProbe n Ω γ B b hEx ((k : ℝ) / ((j : ℝ) + 1)) F)
    (fun k => measurable_extendedTerminalProbe n hn lam Lam m L_b
      hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
      hb_smooth hb_lipschitz hb_coercive hEx ((k : ℝ) / ((j : ℝ) + 1)) F)

end EvolutionData
end

end HypoellipticAleksandrov.KineticAleksandrov
