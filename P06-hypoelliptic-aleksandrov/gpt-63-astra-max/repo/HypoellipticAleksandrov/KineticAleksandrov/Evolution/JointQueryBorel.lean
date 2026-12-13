module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.CompositionTrace
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriers
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Kernel composition and composition on bounded Borel data

The composed measure is characterized by the terminal measures, using composition on smooth compact
probes. All equalities hold at every source state.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set
open scoped ProbabilityTheory ENNReal

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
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
    σ r τ hσr hrτ :
    κ σ τ (hσr.trans hrτ) = κ r τ hrτ ∘ₖ κ σ r hσr := by
  have := isFiniteKernel_terminalFiberKernel n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx σ r hσr
  have := isFiniteKernel_terminalFiberKernel n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx r τ hrτ
  apply ProbabilityTheory.Kernel.ext
  intro p
  let ν := (κ r τ hrτ ∘ₖ κ σ r hσr) p
  let νa := ν.map ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
  have hmass : νa univ ≤ 1 := by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
    rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    calc
      (∫⁻ x, κ r τ hrτ x univ ∂κ σ r hσr p) ≤ ∫⁻ _x, 1 ∂κ σ r hσr p :=
        lintegral_mono (terminalFiberKernel_univ_le_one n hn lam Lam m L_b
          hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
          hb_smooth hb_lipschitz hb_coercive hEx r τ hrτ)
      _ = κ σ r hσr p univ := by rw [lintegral_const, one_mul]
      _ ≤ 1 := terminalFiberKernel_univ_le_one n hn lam Lam m L_b
        hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
        hb_smooth hb_lipschitz hb_coercive hEx σ r hσr p
  have hint (F : BoundedBorel (EvolutionAmbientState n))
      (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
      (∫ x, F x ∂νa) = terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
        σ τ (hσr.trans hrτ) p F hF := by
    rw [(MeasurableEmbedding.subtype_coe
      (measurableSet_evolutionStateSet_of_isOpen
        (isOpen_of_isAdmissibleEvolutionDomain hΩ))).integral_map]
    change (∫ x, terminalStateDatum F x ∂(κ r τ hrτ ∘ₖ κ σ r hσr) p) = _
    rw [ProbabilityTheory.Kernel.integral_comp (integrable_boundedBorel (terminalStateDatum F) _)]
    simp_rw [← terminalOperators_apply]
    rw [← (congrArg (· p)
      (terminalOperators_comp_smooth n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
        σ r τ hσr hrτ F hF))]
    exact terminalOperators_apply_smooth n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      σ τ (hσr.trans hrτ) p F hF
  have heq := terminalMeasure_eq_of_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    (evolutionQueryOfState Ω γ σ τ (hσr.trans hrτ) p) νa hmass (map_subtype_val_restrict (measurableSet_evolutionStateSet_of_isOpen
      (isOpen_of_isAdmissibleEvolutionDomain hΩ)) ν) hint
  have hm := congrArg (Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)) heq
  rw [(MeasurableEmbedding.subtype_coe
    (measurableSet_evolutionStateSet_of_isOpen
      (isOpen_of_isAdmissibleEvolutionDomain hΩ))).comap_map] at hm
  exact hm.symm

/-- The terminal operators compose on every bounded Borel datum. -/
theorem terminalOperators_comp
    σ r τ hσr hrτ :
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

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Terminal-time error for fixed compact probes

A fixed smooth compact datum has one global generator bound. On every short slab where
it vanishes on the lateral boundary, composition propagates the terminal barrier error
to all earlier sources. No bound uniform over arbitrary terminal data is asserted.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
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
    τ F
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ M, 0 ≤ M ∧ ∀ q (hτq : τ ≤ q)
      (hFq : IsSmoothCompactTerminalDatum Ω γ q F),
      (∀ z ∈ movingClosedSlab Ω γ τ q,
        z.position ∈ frontier (movingDomain Ω γ z.time) →
          F (z.position, z.velocity) = 0) →
      ∀ σ hστ p,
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
    rw [← hrep]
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
    exact (congrArg (· p)
      ((P₀ σ τ hστ).map_sub (P₀ τ q hτq (terminalStateDatum F))
        (terminalStateDatum F))).symm
  rw [heq, terminalOperators_apply]
  exact abs_integral_boundedBorel_le D _
    (terminalFiberKernel_univ_le_one n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p)
    (mul_nonneg (sub_nonneg.mpr hτq) hM0) herr

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set Filter
open scoped Topology

/-! # Compact terminal supports under a continuous moving boundary -/

section
variable {n : ℕ} {Ω : Set (PDE.Vec n)}

section
variable (hΩ : IsOpen Ω) {γ : ℝ → PDE.Vec n}
include hΩ

section
variable (hγ : Continuous γ)
include hγ

/-- The time-state set of interior terminal states is open for a continuous motion. -/
theorem isOpen_terminal_state_graph :
    IsOpen {q : ℝ × EvolutionAmbientState n | q.2 ∈ evolutionStateSet Ω γ q.1} := by
  have hc : Continuous (fun q : ℝ × EvolutionAmbientState n => q.2.1 - γ q.1) :=
    (continuous_fst.comp continuous_snd).sub (hγ.comp continuous_fst)
  convert hΩ.preimage hc using 1
  ext q
  exact and_iff_left (mem_univ _ ) |>.trans mem_movingDomain_iff

/-- A compact interior terminal support remains interior for all nearby terminal times. -/
theorem IsCompact.eventually_subset_terminal_state
    {K} (hK : IsCompact K) {τ}
    (hKT : K ⊆ evolutionStateSet Ω γ τ) :
    ∀ᶠ t in 𝓝 τ, K ⊆ evolutionStateSet Ω γ t := by
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  exact (isOpen_terminal_state_graph hΩ hγ).mem_nhds (hKT hx)

/-- A compact interior datum remains a valid terminal datum on a whole time window. -/
theorem IsSmoothCompactTerminalDatum.exists_terminal_window {τ}
    {F}
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ δ, 0 < δ ∧ ∀ t, dist t τ < δ →
      IsSmoothCompactTerminalDatum Ω γ t F := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp
    (IsCompact.eventually_subset_terminal_state hΩ hγ hF.2.1 hF.2.2)
  exact ⟨δ, hδ, fun t ht => ⟨hF.1, hF.2.1, hb ht⟩⟩

end

/-- If a fixed datum is supported inside every fiber of a slab, it vanishes on each
lateral frontier of that slab. -/
theorem terminalDatum_zero_lateral_of_support
    {a T} {F : BoundedBorel (EvolutionAmbientState n)}
    (hs : ∀ t ∈ Icc a T, tsupport F ⊆ evolutionStateSet Ω γ t) :
    ∀ p ∈ movingClosedSlab Ω γ a T,
      p.position ∈ frontier (movingDomain Ω γ p.time) → F (p.position, p.velocity) = 0 := by
  intro p hp hfr
  apply Function.notMem_support.mp
  intro hnon
  rw [(isOpen_movingDomain hΩ p.time).frontier_eq] at hfr
  exact hfr.2 (hs p.time ⟨hp.1, hp.2.1⟩ (subset_closure hnon)).1

end

/-- The actual kinetic starting point of a valid evolution query. -/
def evolutionQueryPoint {γ : ℝ → PDE.Vec n}
    (q : EvolutionQuery Ω γ) : KineticPoint n := ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩

/-- Extracting the actual starting point is continuous on the valid query subtype. -/
theorem continuous_evolutionQueryPoint
    {γ} : Continuous (@evolutionQueryPoint n Ω γ) :=
      KineticPoint.continuous_mk (continuous_fst.comp continuous_subtype_val)
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

end

open MeasureTheory

/-! # Measurable countable-valued upper time approximations -/

/-- The integer index of the upper mesh approximation of a terminal time. -/
def terminalTimeMeshIndex (j : ℕ) (τ : ℝ) : ℤ := Int.ceil (τ * ((j : ℝ) + 1))

/-- The upper mesh approximation, with mesh size `1 / (j + 1)`. -/
def terminalTimeMesh (j : ℕ) (τ : ℝ) : ℝ :=
  (terminalTimeMeshIndex j τ : ℝ) / ((j : ℝ) + 1)

/-- The mesh index is Borel measurable. -/
theorem measurable_terminalTimeMeshIndex j : Measurable (terminalTimeMeshIndex j) :=
  Int.measurable_ceil.comp (measurable_id.mul_const _)

/-- Every upper mesh approximation is at least the original time. -/
theorem le_terminalTimeMesh j τ : τ ≤ terminalTimeMesh j τ := by
  rw [terminalTimeMesh, le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)]
  exact Int.le_ceil _

/-- Upper mesh times tend to their original terminal time. -/
theorem tendsto_terminalTimeMesh τ :
    Tendsto (fun j => terminalTimeMesh j τ) atTop (𝓝 τ) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp [fun j => Real.norm_of_nonneg (sub_nonneg.mpr (le_terminalTimeMesh j τ))]
  exact squeeze_zero (fun j => sub_nonneg.mpr (le_terminalTimeMesh j τ))
    (fun j => by
        dsimp [terminalTimeMesh, terminalTimeMeshIndex]
        field_simp
        linarith only [Int.ceil_lt_add_one (τ * ((j : ℝ) + 1))]) tendsto_one_div_add_atTop_nhds_zero_nat

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Measurable extensions of fixed-terminal classical probes

The extension is zero outside the past cylinder and for inadmissible terminal data.
It is used only to form countable measurable upper-time approximations, never as a
solution of an off-domain or reversed-time evolution problem.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set

/-- A measurable countable family of functions can be evaluated at a measurable mesh index
and at the actual query point. -/
theorem measurable_mesh_query_lookup {n} {Ω}
    {γ} j (v : ℤ → KineticPoint n → ℝ)
    (hv : ∀ k, Measurable (v k)) :
    Measurable (fun q : EvolutionQuery Ω γ =>
      v (terminalTimeMeshIndex j q.1.2.1) (evolutionQueryPoint q)) := by
  have hm : Measurable (fun z : ℤ × KineticPoint n => v z.1 z.2) :=
    measurable_from_prod_countable_right hv
  exact hm.comp (((measurable_terminalTimeMeshIndex j).comp
    (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))).prodMk
    continuous_evolutionQueryPoint.measurable)

/-- Evaluating a countable measurable family at a measurable index is measurable. -/
theorem measurable_countable_lookup {X} [MeasurableSpace X]
    I (v : ℤ → X → ℝ) (hv : ∀ k, Measurable (v k)) (hI : Measurable I) :
    Measurable (fun x => v (I x) x) := by
  have hLookup : Measurable (fun z : ℤ × X => v z.1 z.2) :=
    measurable_from_prod_countable_right hv
  exact hLookup.comp (hI.prodMk measurable_id)

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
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
def extendedTerminalProbe (n : ℕ) (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
    (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
    (hEx : ClassicalTerminalExistence Ω γ B b)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)) : KineticPoint n → ℝ := by
  classical
  exact if hF : IsSmoothCompactTerminalDatum Ω γ τ F then
    (evolutionPastClosedCylinder Ω γ τ).indicator (hEx τ F hF).choose
  else 0

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Joint Borel evaluations of fixed admissible terminal probes

Upper countable-valued terminal times approximate every valid query, including the
endpoint. The proved terminal barrier and composition control the approximation.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set Filter
open scoped Topology

/-- The integral of a fixed probe at admissible terminal times, and zero at the other times. -/
def validTerminalProbeIntegral (n : ℕ) (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
    (μ : EvolutionQuery Ω γ → Measure (EvolutionAmbientState n))
    (F : BoundedBorel (EvolutionAmbientState n)) (q : EvolutionQuery Ω γ) : ℝ := by
  classical
  exact if IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F then ∫ x, F x ∂(μ q) else 0

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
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

local notation "μT" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- Fixed compact smooth test integrals are jointly measurable on the subtype of queries
where the test datum is supported in the terminal fiber. -/
theorem measurable_terminal_probe_on_admissible_queries
    F :
    Measurable (fun q : {q : EvolutionQuery Ω γ //
      IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F} => ∫ x, F x ∂(μT q.1)) := by
  apply measurable_of_tendsto_metrizable
    (fun j => (measurable_mesh_query_lookup j
        (fun k => extendedTerminalProbe n Ω γ B b hEx (k / ((j : ℝ) + 1)) F)
        (fun k => by
            classical
            unfold extendedTerminalProbe
            split_ifs with hF
            · exact (hEx (k / ((j : ℝ) + 1)) F hF).choose_spec.1.2.1.measurable_piecewise continuousOn_const
                ((isClosed_le continuous_time continuous_const).inter
                  (isClosed_setOf_mem_closure_movingDomain hγ.1)).measurableSet
            · exact measurable_const)).comp measurable_subtype_coe)
  apply tendsto_pi_nhds.mpr
  intro q
  let τ := q.1.1.2.1
  let σ := q.1.1.1
  let p : EvolutionState Ω γ σ := ⟨q.1.1.2.2, q.1.2.2⟩
  obtain ⟨δ, hδ, hwindow⟩ := q.2.exists_terminal_window
    (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1
  obtain ⟨M, hM0, herr⟩ := terminalOperators_terminal_time_error n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx τ F q.2
  have hevent : ∀ᶠ j in atTop,
      |extendedTerminalProbe n Ω γ B b hEx (terminalTimeMesh j τ) F (evolutionQueryPoint q.1) -
        P₀ σ τ q.1.2.1 (terminalStateDatum F) p| ≤ (terminalTimeMesh j τ - τ) * M := by
    filter_upwards [(tendsto_terminalTimeMesh τ).eventually (Metric.ball_mem_nhds τ hδ)] with j hj
    have hτj := le_terminalTimeMesh j τ
    have hFj := hwindow (terminalTimeMesh j τ) hj
    have hh := herr (terminalTimeMesh j τ) hτj hFj
      (terminalDatum_zero_lateral_of_support (isOpen_of_isAdmissibleEvolutionDomain hΩ) (by
        intro t ht
        have hd := sub_le_sub_right ht.2 τ
        rw [← abs_of_nonneg (sub_nonneg.mpr hτj), ← abs_of_nonneg (sub_nonneg.mpr ht.1),
          ← Real.dist_eq, ← Real.dist_eq] at hd
        exact (hwindow t (hd.trans_lt hj)).2.2))
      σ q.1.2.1 p
    change |extendedTerminalProbe n Ω γ B b hEx (terminalTimeMesh j τ) F
      ⟨σ, p.1.1, p.1.2⟩ - P₀ σ τ q.1.2.1 (terminalStateDatum F) p| ≤ _
    have extendedTerminalProbe_eq_operator :
      extendedTerminalProbe n Ω γ B b hEx (terminalTimeMesh j τ) F
      ⟨σ, p.1.1, p.1.2⟩ = P₀ σ (terminalTimeMesh j τ) (q.1.2.1.trans hτj) (terminalStateDatum F) p := by
      rw [extendedTerminalProbe, dite_eq_left hFj,
        indicator_of_mem (mk_mem_evolutionPastClosedCylinder (q.1.2.1.trans hτj) p), terminalOperators_apply_smooth]
      exact (terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
        σ (terminalTimeMesh j τ) (q.1.2.1.trans hτj) p F hFj _ (hEx (terminalTimeMesh j τ) F hFj).choose_spec.1).symm
    rw [extendedTerminalProbe_eq_operator]
    exact hh
  have hlim : Tendsto (fun j => extendedTerminalProbe n Ω γ B b hEx
      (terminalTimeMesh j τ) F (evolutionQueryPoint q.1)) atTop
      (𝓝 (P₀ σ τ q.1.2.1 (terminalStateDatum F) p)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun j => abs_nonneg _) hevent
    simpa using ((tendsto_terminalTimeMesh τ).sub_const τ).mul_const M
  have heq := ((terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q.1).2.2 F q.2).symm
  rw [← terminalOperators_apply_smooth] at heq
  rw [heq] at hlim
  exact hlim

/-- A fixed smooth compact test integral, taken as zero when the test is not admissible,
is jointly measurable on the entire valid query space. -/
theorem measurable_valid_terminal_probe
    (F : BoundedBorel (EvolutionAmbientState n))
    (hFs : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F) :
    Measurable (validTerminalProbeIntegral n Ω γ μT F) := by
  classical
  unfold validTerminalProbeIntegral
  let D : Set (EvolutionQuery Ω γ) :=
    {q | IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F}
  have hs : MeasurableSet D := by
    simpa [D, IsSmoothCompactTerminalDatum, hFs, hFc] using
      (show IsOpen {τ : ℝ | tsupport ↑F ⊆ evolutionStateSet Ω γ τ} from by
          apply isOpen_iff_mem_nhds.mpr
          intro τ hτ
          exact IsCompact.eventually_subset_terminal_state (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 hFc hτ).measurableSet.preimage
            (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))
  apply measurable_of_restrict_of_restrict_compl hs
  · convert measurable_terminal_probe_on_admissible_queries n hn lam Lam m L_b
      hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
      hb_smooth hb_lipschitz hb_coercive hEx F using 1
    funext q
    exact ite_eq_left q.2
  · have hf : Dᶜ.domRestrict (fun q : EvolutionQuery Ω γ =>
        if IsSmoothCompactTerminalDatum Ω γ q.1.2.1 F then ∫ x, F x ∂μT q else 0) =
        (fun _ : ↥(Dᶜ) => (0 : ℝ)) := by
      funext q
      exact ite_eq_right q.2
    rw [hf]
    exact measurable_const

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set Function Filter
open scoped Topology

/-! # Compact smooth time-state probes and their terminal slices -/

section
variable {n : ℕ}

/-- Restrict a bounded Borel time-state probe to a terminal time. -/
def jointTerminalProbeSlice
    (Φ : BoundedBorel (ℝ × EvolutionAmbientState n)) (τ : ℝ) :
    BoundedBorel (EvolutionAmbientState n) :=
  ⟨fun x => Φ (τ, x), Φ.measurable.comp (measurable_const.prodMk measurable_id), by
    obtain ⟨C, hC0, hC⟩ := Φ.exists_bound
    exact ⟨C, hC0, fun x => hC (τ, x)⟩⟩

/-- Every slice of a smooth compact time-state probe is smooth and compactly supported. -/
theorem jointTerminalProbeSlice_regular
    (Φ : BoundedBorel (ℝ × EvolutionAmbientState n))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hc : HasCompactSupport Φ) τ :
    ContDiff ℝ (⊤ : ℕ∞) (jointTerminalProbeSlice Φ τ) ∧
      HasCompactSupport (jointTerminalProbeSlice Φ τ) := by
  refine ⟨hΦ.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  apply HasCompactSupport.intro (hc.image continuous_snd)
  intro x hx
  apply notMem_support.mp
  intro hnon
  exact hx ⟨(τ, x), subset_closure hnon, rfl⟩

end

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Jointly measurable integrals of compact time-state probes -/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set Filter
open scoped Topology

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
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

local notation "μT" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- Integrating a smooth compact graph-supported time-state probe against the terminal
measure at its own terminal time is jointly Borel measurable. -/
theorem measurable_joint_terminal_probe
    (Φ : BoundedBorel (ℝ × EvolutionAmbientState n))
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hc : HasCompactSupport Φ)
    (hs : tsupport Φ ⊆ {z : ℝ × EvolutionAmbientState n |
      z.2 ∈ evolutionStateSet Ω γ z.1}) :
    Measurable (fun q => ∫ x, Φ (q.1.2.1, x) ∂(μT q)) := by
  let A (j : ℕ) (q : EvolutionQuery Ω γ) := validTerminalProbeIntegral n Ω γ μT
    (jointTerminalProbeSlice Φ (terminalTimeMesh j q.1.2.1)) q
  have hA (j : ℕ) : Measurable (A j) := by
    apply measurable_countable_lookup
      (fun q => terminalTimeMeshIndex j q.1.2.1)
      (fun k q => validTerminalProbeIntegral n Ω γ μT
        (jointTerminalProbeSlice Φ (k / ((j : ℝ) + 1))) q)
    · intro k
      obtain ⟨hr, hcompact⟩ := jointTerminalProbeSlice_regular Φ hΦ hc
        (k / ((j : ℝ) + 1))
      exact measurable_valid_terminal_probe n hn lam Lam m L_b
        hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
        hb_smooth hb_lipschitz hb_coercive hEx _ hr hcompact
    · exact (measurable_terminalTimeMeshIndex j).comp
        (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))
  apply measurable_of_tendsto_metrizable hA
  apply tendsto_pi_nhds.mpr
  intro q
  have : IsFiniteMeasure (μT q) := ⟨(terminalMeasure_spec n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx q).1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨C, _, hC⟩ := Φ.exists_bound
  have hlim := tendsto_integral_of_dominated_convergence (μ := μT q)
    (F := fun j x => Φ (terminalTimeMesh j q.1.2.1, x))
    (f := fun x => Φ (q.1.2.1, x)) (fun _ => C)
    (fun j => (Φ.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const C)
    (fun j => Eventually.of_forall fun x => hC (terminalTimeMesh j q.1.2.1, x))
    (Eventually.of_forall fun x => hΦ.continuous.continuousAt.tendsto.comp
      ((tendsto_terminalTimeMesh q.1.2.1).prodMk_nhds tendsto_const_nhds))
  apply hlim.congr'
  filter_upwards [(tendsto_terminalTimeMesh q.1.2.1).eventually
    (show ∀ᶠ t in 𝓝 q.1.2.1, IsSmoothCompactTerminalDatum Ω γ q.1.2.1 (jointTerminalProbeSlice Φ t) from by
        filter_upwards [(((hc.inter_right
          (((isOpen_movingDomain (isOpen_of_isAdmissibleEvolutionDomain hΩ) q.1.2.1).prod isOpen_univ).isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed).isOpen_compl.mem_nhds (by
          rintro ⟨z, hz, hzt⟩
          have hi := hs hz.1
          change z.2 ∈ evolutionStateSet Ω γ z.1 at hi
          rw [hzt] at hi
          exact hz.2 hi)] with t ht
        obtain ⟨hr, hcompact⟩ := jointTerminalProbeSlice_regular Φ hΦ hc t
        refine ⟨hr, hcompact, ?_⟩
        intro x hx
        by_contra hxu
        exact ht ⟨(t, x), ⟨tsupport_comp_subset_preimage Φ (continuous_const.prodMk continuous_id) hx, hxu⟩, rfl⟩)] with j hj
  exact (ite_eq_left hj).symm

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Jointly measurable smooth ambient test integrals

Increasing compact time-state cutoffs exhaust the actual moving graph. Their integrals
are jointly measurable, and dominated convergence removes the cutoffs using the support of the
terminal measures.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set Filter
open scoped Topology

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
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

local notation "μT" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- Integrals of arbitrary bounded ambient smooth probes against the terminal measures
are jointly measurable, without any terminal-support premise on the probe. -/
theorem measurable_integral_terminal_smooth
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    Measurable (fun q => ∫ x, F x ∂(μT q)) := by
  obtain ⟨χ, hχ, hb, _, hcover⟩ := exists_increasing_smooth_interior_cutoffs
    (isOpen_terminal_state_graph (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1)
  obtain ⟨C, hC0, hC⟩ := F.exists_bound
  have hbound j z : |χ j z * F z.2| ≤ C := by
    rw [abs_mul, abs_of_nonneg (hb j z).1]
    exact (mul_le_mul_of_nonneg_right (hb j z).2 (abs_nonneg _)).trans
      (by simpa using hC z.2)
  let Φ j : BoundedBorel (ℝ × EvolutionAmbientState n) :=
    ⟨fun z => χ j z * F z.2,
      (hχ j).1.continuous.measurable.mul (F.measurable.comp measurable_snd),
      ⟨C, hC0, hbound j⟩⟩
  have hΦr j :=
    (hχ j).1.mul (hF.comp contDiff_snd)
  have hΦc j : HasCompactSupport (Φ j) := (hχ j).2.1.mul_right
  have hΦs j : tsupport (Φ j) ⊆
      {z : ℝ × EvolutionAmbientState n | z.2 ∈ evolutionStateSet Ω γ z.1} :=
    tsupport_mul_subset_left.trans (hχ j).2.2
  apply measurable_of_tendsto_metrizable
    (fun j => measurable_joint_terminal_probe n hn lam Lam m L_b
      hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
      hb_smooth hb_lipschitz hb_coercive hEx (Φ j) (hΦr j) (hΦc j) (hΦs j))
  apply tendsto_pi_nhds.mpr
  intro q
  have hspec := terminalMeasure_spec n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx q
  have : IsFiniteMeasure (μT q) := ⟨hspec.1.trans_lt ENNReal.one_lt_top⟩
  have ha : ∀ᵐ x ∂μT q, x ∈ evolutionStateSet Ω γ q.1.2.1 := by
    apply ae_iff.mpr
    change (μT q) (evolutionStateSet Ω γ q.1.2.1)ᶜ = 0
    rw [← hspec.2.1, Measure.restrict_apply
      (measurableSet_evolutionStateSet_of_isOpen (isOpen_of_isAdmissibleEvolutionDomain hΩ)).compl]
    simp
  apply tendsto_integral_of_dominated_convergence
    (F := fun j x => Φ j (q.1.2.1, x)) (f := F) (fun _ => C)
    (fun j => ((Φ j).measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const C)
    (fun j => Eventually.of_forall fun x => hbound j (q.1.2.1, x))
  filter_upwards [ha] with x hx
  obtain ⟨N, hN⟩ := hcover (q.1.2.1, x) hx
  apply tendsto_const_nhds.congr'
  apply eventually_atTop.mpr
  refine ⟨N, fun j hj => ?_⟩
  grind

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open MeasureTheory Set
open scoped CompactlySupported

/-! # Ambient smooth compact probes determine Borel measure families -/

/-- A compactly supported continuous scalar probe regarded as bounded Borel data. -/
def compactProbeDatum {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : C_c(X, ℝ)) : BoundedBorel X :=
  ⟨f, f.continuous.measurable, ⟨‖f.toBoundedContinuousFunction‖, norm_nonneg _, fun x => by
    simpa only [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
      Real.norm_eq_abs] using f.toBoundedContinuousFunction.norm_coe_le_norm x⟩⟩

/-- Ambient smooth compact probes are uniformly dense in continuous compact probes. -/
theorem exists_smooth_compact_probe_close
    {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : C_c(E, ℝ)) ε (hε : 0 < ε) :
    ∃ g : C_c(E, ℝ), ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x, |g x - f x| ≤ ε := by
  obtain ⟨φ, hφ, hc, _, hclose⟩ := exists_smooth_compactSupport_close isOpen_univ
    (f.comp (Homeomorph.Set.univ E).toCocompactMap) ε hε
  exact ⟨⟨⟨φ, hφ.continuous⟩, hc⟩, hφ, fun x => hclose ⟨x, mem_univ _⟩⟩

/-- A subprobability measure family is Borel when all ambient smooth compact probe
integrals are Borel. This uses the dense-probe and measure measurability APIs. -/
theorem measurable_measure_family_of_smooth_tests
    {E α} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace α]
    (ν : α → Measure E) [∀ a, IsFiniteMeasure (ν a)] (hmass : ∀ a, ν a univ ≤ 1)
    (H : ∀ f : C_c(E, ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      Measurable (fun a => ∫ x, f x ∂ν a)) : Measurable ν := by
  apply measurable_of_integral_measurable ν
  apply measurable_integral_of_dense (T := fun f : ({f : C_c(E, ℝ) // ContDiff ℝ (⊤ : ℕ∞) f}) => f.1) ν hmass
  · intro f ε hε
    obtain ⟨g, hg, hclose⟩ := exists_smooth_compact_probe_close f ε hε
    exact ⟨⟨g, hg⟩, hclose⟩
  · intro f
    exact H f.1 f.2

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Joint Borel measurability of the characterized terminal measures -/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set
open scoped CompactlySupported

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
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

local notation "μT" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The terminal measure family is jointly Borel on the actual valid
query subtype, including the equal-time endpoint. -/
theorem measurable_terminalMeasure : Measurable (fun q => μT q) := by
  have hmass q :=
    (terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q).1
  have (q : EvolutionQuery Ω γ) : IsFiniteMeasure (μT q) :=
    ⟨(hmass q).trans_lt ENNReal.one_lt_top⟩
  apply measurable_measure_family_of_smooth_tests μT hmass
  intro f hf
  exact measurable_integral_terminal_smooth n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx (compactProbeDatum f) hf

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov
