module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TerminalMeasure
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.DomainDominationComparison
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE ENNReal
open HypoellipticAleksandrov MeasureTheory Set
open scoped ProbabilityTheory

section
open HypoellipticAleksandrov.Parabolic
open scoped ENNReal
section Outside

variable {n : ℕ}

/-- Clause 6 of the antecedent identifies the integral of a terminal datum against the master
measure of a query with the `P'` value of the restricted datum. -/
theorem integral_master_eq_operator {Ω' : Set (Vec n)} {γ' : ℝ → Vec n}
    (hΩ' : IsAdmissibleEvolutionDomain Ω') (K' : MovingFiberKernel Ω' γ')
    (P' : TerminalOperatorFamily Ω' γ') {τ : ℝ}
    (h6 : ∀ (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω' γ' σ)
      (f : BoundedBorel (EvolutionState Ω' γ' τ)),
        P' σ τ hστ f p = ∫ q, f q ∂(K'.fiberKernel
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ') σ τ hστ p))
    (σ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω' γ' σ)
    (F : BoundedBorel (EvolutionAmbientState n)) :
    P' σ τ hστ (terminalStateDatum F) p =
      ∫ x, F x ∂(K'.master (evolutionQueryOfState Ω' γ' σ τ hστ p)) := by
  rw [h6 σ τ hστ p (terminalStateDatum F),
    ← MovingFiberKernel.map_fiberKernel_eq_master K'
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ') σ τ hστ p,
    integral_map measurable_subtype_coe.aemeasurable F.measurable.aestronglyMeasurable]
  rfl

end Outside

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

/-- Domain domination at the level of master measures, from clauses 1 and 6 of the antecedent only:
the master measure of ANY small kernel `K'` with the clause-1 solution representation and the
clause-6 operator integral is dominated by the terminal measure of the corresponding large query. -/
theorem terminalMeasure_domination
    (Ω' : Set (Vec n)) (γ' : ℝ → Vec n)
    (hΩ' : IsAdmissibleEvolutionDomain Ω') (hγ' : IsContinuousPiecewiseC1 γ')
    (hsub : ∀ σ, movingDomain Ω' γ' σ ⊆ movingDomain Ω γ σ)
    (P' : TerminalOperatorFamily Ω' γ') (K' : MovingFiberKernel Ω' γ')
    (h1 : ∀ (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)),
      IsSmoothCompactTerminalDatum Ω' γ' τ F →
        ∃ u : KineticPoint n → ℝ,
          IsClassicalTerminalSolution Ω' γ' B b τ F u ∧
          (∀ (σ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω' γ' σ),
            u ⟨σ, p.1.1, p.1.2⟩ = P' σ τ hστ (terminalStateDatum F) p) ∧
          (∀ v : KineticPoint n → ℝ,
            IsClassicalTerminalSolution Ω' γ' B b τ F v →
              EqOn v u (evolutionPastClosedCylinder Ω' γ' τ)))
    (h6 : ∀ (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω' γ' σ)
      (f : BoundedBorel (EvolutionState Ω' γ' τ)),
        P' σ τ hστ f p = ∫ q, f q ∂(K'.fiberKernel
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ') σ τ hστ p))
    (q' : EvolutionQuery Ω' γ') :
    K'.master q' ≤ μ (largeQueryOfSmall hsub q') := by
  obtain ⟨⟨σ, τ, w⟩, hστ, hw⟩ := q'
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩ
  have hΩo' := isOpen_of_isAdmissibleEvolutionDomain hΩ'
  have hU : IsOpen (evolutionStateSet Ω' γ' τ) := (isOpen_movingDomain hΩo' τ).prod isOpen_univ
  have hspec := terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    (largeQueryOfSmall hsub ⟨(σ, τ, w), hστ, hw⟩)
  have hfinν : IsFiniteMeasure (K'.master ⟨(σ, τ, w), hστ, hw⟩) :=
    ⟨(K'.mass_le_one ⟨(σ, τ, w), hστ, hw⟩).trans_lt one_lt_top⟩
  have hfinμ : IsFiniteMeasure (μ (largeQueryOfSmall hsub ⟨(σ, τ, w), hστ, hw⟩)) :=
    ⟨hspec.1.trans_lt one_lt_top⟩
  refine measure_le_of_smooth_integral_le hU (K'.terminal_support ⟨(σ, τ, w), hστ, hw⟩) ?_
  intro f hfs hfc hfU hfnn
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hfs.continuous
  let F : BoundedBorel (EvolutionAmbientState n) :=
    ⟨f, hfs.continuous.measurable, ⟨max C 0, le_max_right _ _,
      fun x => (hC x).trans (le_max_left _ _)⟩⟩
  have hF' : IsSmoothCompactTerminalDatum Ω' γ' τ F := ⟨hfs, hfc, hfU⟩
  have hF : IsSmoothCompactTerminalDatum Ω γ τ F :=
    ⟨hfs, hfc, hfU.trans fun x hx => ⟨hsub τ hx.1, mem_univ _⟩⟩
  obtain ⟨u', hu', hrep, -⟩ := h1 τ F hF'
  obtain ⟨u, hu, -, -⟩ := hEx τ F hF
  have hcmp := classical_le_of_subdomain hΩo hΩo' hγ.1 hγ'.1 hsub hlam hB_ell hb_lipschitz
    hu hu' hfnn ⟨σ, w.1, w.2⟩ ⟨hστ, subset_closure hw.1⟩
  have hA := integral_master_eq_operator hΩ' K' P' h6 σ hστ ⟨w, hw⟩ F
  have hlhs : ∫ x, f x ∂(K'.master ⟨(σ, τ, w), hστ, hw⟩) = u' ⟨σ, w.1, w.2⟩ :=
    ((hrep σ hστ ⟨w, hw⟩).trans hA).symm
  have hS := terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ
    ⟨w, ⟨hsub σ hw.1, hw.2⟩⟩ F hF u hu
  have hrhs : ∫ x, f x ∂(μ (largeQueryOfSmall hsub ⟨(σ, τ, w), hστ, hw⟩)) =
      u ⟨σ, w.1, w.2⟩ := (hspec.2.2 F hF).trans hS
  rw [hlhs, hrhs]
  exact hcmp

/-- Domain domination for every moving fiber kernel `K` whose master measures are the
terminal measures `μ q` (the master kernel `K₀` is such a kernel by definition): ANY
smaller admissible problem `(Ω', γ', P', K')` satisfying the complete eight-clause antecedent of
the fourteenth conjunct is zero-extension dominated by `K`. -/
theorem terminalKernel_domain_domination_of_master_eq
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = μ q) :
    ∀ (Ω' : Set (Vec n)) (γ' : ℝ → Vec n)
            (hΩ' : IsAdmissibleEvolutionDomain Ω')
            (hγ' : IsContinuousPiecewiseC1 γ')
            (hsub : ∀ σ, movingDomain Ω' γ' σ ⊆
              movingDomain Ω γ σ)
            (P' : TerminalOperatorFamily Ω' γ')
            (K' : MovingFiberKernel Ω' γ'),
          ((∀ (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)),
              IsSmoothCompactTerminalDatum Ω' γ' τ F →
                ∃ u : KineticPoint n → ℝ,
                  IsClassicalTerminalSolution Ω' γ' B b τ F u ∧
                  (∀ (σ : ℝ) (hστ : σ ≤ τ)
                      (p : EvolutionState Ω' γ' σ),
                    u ⟨σ, p.1.1, p.1.2⟩ =
                      P' σ τ hστ (terminalStateDatum F) p) ∧
                  (∀ v : KineticPoint n → ℝ,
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
          MovingFiberKernel.IsZeroExtensionDominatedBy K' K hsub := by
  rintro Ω' γ' hΩ' hγ' hsub P' K' ⟨h1, -, -, -, -, h6, -, -⟩ q'
  rw [hK]
  exact terminalMeasure_domination n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    Ω' γ' hΩ' hγ' hsub P' K' h1 h6 q'

end EvolutionData
end

section
open HypoellipticAleksandrov.Parabolic
open scoped CompactlySupported ENNReal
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
local notation "ℓ_" => terminalFunctional n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "ν_" => terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "μ" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- For fixed times `σ ≤ τ` the fiber measure of the terminal measure depends
measurably on the source state. -/
theorem measurable_terminalFiberMeasure
    (σ τ : ℝ) (hστ : σ ≤ τ) :
    Measurable (fun p : EvolutionState Ω γ σ =>
      Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (μ (evolutionQueryOfState Ω γ σ τ hστ p))) := by
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩ
  have hfun : (fun p : EvolutionState Ω γ σ =>
      Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (μ (evolutionQueryOfState Ω γ σ τ hστ p))) = fun p => ν_ σ τ hστ p := by
    funext p
    exact comap_terminalMeasure_eq_rieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      (evolutionQueryOfState Ω γ σ τ hστ p)
  rw [hfun]
  have := locallyCompactSpace_evolutionState (γ := γ) (τ := τ) hΩo
  have hfin : ∀ p, IsFiniteMeasure (ν_ σ τ hστ p) := fun p =>
    isFiniteMeasure_terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p
  have hmass : ∀ p, ν_ σ τ hστ p univ ≤ 1 := fun p =>
    terminalFiberRieszMeasure_univ_le_one n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p
  refine measurable_of_integral_measurable (fun p => ν_ σ τ hστ p) ?_
  refine measurable_integral_of_dense (terminalProbeCcLinear (Ω := Ω) (γ := γ) (τ := τ))
    (fun p => ν_ σ τ hστ p) hmass
    (fun f ε hε => exists_terminalProbe_close hΩo f ε hε) (fun F => ?_)
  have hint : (fun p : EvolutionState Ω γ σ => ∫ x, terminalProbeCcLinear F x ∂(ν_ σ τ hστ p)) =
      fun p => S σ τ hστ p (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F) := by
    funext p
    rw [integral_terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p]
    exact (terminalFunctional_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p).2
      (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)
      (terminalProbeCcLinear F) fun x => rfl
  rw [hint]
  exact (continuous_terminalValue_source n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ
    (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)).measurable

/-- The fixed-time fiber kernel `κ σ τ hστ`, defined literally as the measurable
fiber-measure function of `measurable_terminalFiberMeasure`. -/
def terminalFiberKernel (σ τ : ℝ) (hστ : σ ≤ τ) :
    ProbabilityTheory.Kernel (EvolutionState Ω γ σ) (EvolutionState Ω γ τ) :=
  ⟨fun p : EvolutionState Ω γ σ =>
      Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (μ (evolutionQueryOfState Ω γ σ τ hστ p)),
    measurable_terminalFiberMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ⟩

local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The value of the fiber kernel at a source state. -/
theorem terminalFiberKernel_apply (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    κ σ τ hστ p =
      Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (μ (evolutionQueryOfState Ω γ σ τ hστ p)) :=
  rfl

/-- The fiber kernel has mass at most one. -/
theorem terminalFiberKernel_univ_le_one (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    κ σ τ hστ p univ ≤ 1 := by
  have hU := measurableSet_evolutionStateSet_of_isOpen (γ := γ) (τ := τ)
    (isOpen_of_isAdmissibleEvolutionDomain hΩ)
  rw [terminalFiberKernel_apply, (MeasurableEmbedding.subtype_coe hU).comap_apply,
    image_univ, Subtype.range_coe]
  exact (measure_mono (subset_univ _)).trans
    (terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      (evolutionQueryOfState Ω γ σ τ hστ p)).1

/-- The fiber kernel is a finite kernel. -/
theorem isFiniteKernel_terminalFiberKernel (σ τ : ℝ) (hστ : σ ≤ τ) :
    ProbabilityTheory.IsFiniteKernel (κ σ τ hστ) :=
  ⟨⟨1, one_lt_top, fun p =>
    terminalFiberKernel_univ_le_one n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p⟩⟩

end EvolutionData
end

section
open HypoellipticAleksandrov.Parabolic
open scoped CompactlySupported ENNReal
section Outside

/-- Bounded Borel functions are integrable for finite measures. -/
theorem integrable_boundedBorel {Y : Type*} [MeasurableSpace Y] (f : BoundedBorel Y)
    (μ : Measure Y) [IsFiniteMeasure μ] : Integrable (fun y => f y) μ := by
  obtain ⟨C, -, hC⟩ := f.exists_bound
  exact Integrable.of_bound f.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun y => by simpa using hC y)

/-- The integral of a bounded Borel function against a subprobability measure is bounded by
the bound of the function. -/
theorem abs_integral_boundedBorel_le {Y : Type*} [MeasurableSpace Y] (f : BoundedBorel Y)
    (μ : Measure Y) (hμ : μ univ ≤ 1) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, |f y| ≤ C) :
    |∫ y, f y ∂μ| ≤ C := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt one_lt_top⟩
  have hreal : μ.real univ ≤ 1 := by
    rw [Measure.real]
    exact toReal_le_of_le_ofReal zero_le_one (by simpa using hμ)
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => f y) (C := C)
    (Filter.Eventually.of_forall fun y => by simpa using hC y)
  calc |∫ y, f y ∂μ| = ‖∫ y, f y ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ C * μ.real univ := this
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hreal hC0
    _ = C := mul_one C

end Outside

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

/-- The integral of a bounded Borel function against the fiber kernel, as a bounded Borel
function of the source state. -/
def terminalIntegralDatum (σ τ : ℝ) (hστ : σ ≤ τ) (f : BoundedBorel (EvolutionState Ω γ τ)) :
    BoundedBorel (EvolutionState Ω γ σ) :=
  haveI := isFiniteKernel_terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ
  ⟨fun p => ∫ x, f x ∂(κ σ τ hστ p),
    (StronglyMeasurable.integral_kernel f.measurable.stronglyMeasurable :
      StronglyMeasurable fun p => ∫ x, f x ∂(κ σ τ hστ p)).measurable, by
    obtain ⟨C, hC0, hC⟩ := f.exists_bound
    exact ⟨C, hC0, fun p => abs_integral_boundedBorel_le f _
      (terminalFiberKernel_univ_le_one n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p) hC0 hC⟩⟩

/-- Evaluation of `terminalIntegralDatum`. -/
theorem terminalIntegralDatum_apply (σ τ : ℝ) (hστ : σ ≤ τ)
    (f : BoundedBorel (EvolutionState Ω γ τ)) (p : EvolutionState Ω γ σ) :
    terminalIntegralDatum n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ f p =
        ∫ x, f x ∂(κ σ τ hστ p) :=
  rfl

/-- The integral operator against the fiber kernel is the unique real-linear map of
bounded Borel functions with the integral formula. -/
theorem exists_unique_terminalIntegralOperator
    (σ τ : ℝ) (hστ : σ ≤ τ) :
    ∃! T : BoundedBorel (EvolutionState Ω γ τ) →ₗ[ℝ] BoundedBorel (EvolutionState Ω γ σ),
      ∀ (f : BoundedBorel (EvolutionState Ω γ τ)) (p : EvolutionState Ω γ σ),
        T f p = ∫ x, f x ∂(κ σ τ hστ p) := by
  have hfin := isFiniteKernel_terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ
  let T : BoundedBorel (EvolutionState Ω γ τ) →ₗ[ℝ] BoundedBorel (EvolutionState Ω γ σ) :=
    { toFun := terminalIntegralDatum n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ
      map_add' := fun f g => BoundedBorel.ext fun p => by
        simp
        exact integral_add (integrable_boundedBorel f _) (integrable_boundedBorel g _)
      map_smul' := fun c f => BoundedBorel.ext fun p => by
        simp
        exact integral_const_mul c _ }
  refine ⟨T, fun f p => rfl, fun T' hT' => ?_⟩
  exact LinearMap.ext fun f => BoundedBorel.ext fun p => by
    rw [hT' f p]; rfl

/-- The full family of integral operators `P₀ σ τ hστ`, chosen from the `∃!`
statements `exists_unique_terminalIntegralOperator`. -/
def terminalOperators : TerminalOperatorFamily Ω γ :=
  fun σ τ hστ =>
    (exists_unique_terminalIntegralOperator n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ).choose

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The integral formula for the operators. -/
theorem terminalOperators_apply
    (σ τ : ℝ) (hστ : σ ≤ τ)
    (f : BoundedBorel (EvolutionState Ω γ τ)) (p : EvolutionState Ω γ σ) :
    P₀ σ τ hστ f p = ∫ x, f x ∂(κ σ τ hστ p) :=
  (exists_unique_terminalIntegralOperator n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ).choose_spec.1
    f p

/-- At equal times the fiber kernel is the identity kernel (Dirac characterization of the terminal
measure). -/
theorem terminalFiberKernel_self (σ : ℝ) :
    κ σ σ le_rfl = (ProbabilityTheory.Kernel.id :
      ProbabilityTheory.Kernel (EvolutionState Ω γ σ) (EvolutionState Ω γ σ)) := by
  refine ProbabilityTheory.Kernel.ext fun p => ?_
  rw [terminalFiberKernel_apply, ProbabilityTheory.Kernel.id_apply,
    terminalMeasure_eq_dirac n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ p]
  have hU := measurableSet_evolutionStateSet_of_isOpen (γ := γ) (τ := σ)
    (isOpen_of_isAdmissibleEvolutionDomain hΩ)
  have hemb := MeasurableEmbedding.subtype_coe hU
  refine Measure.ext fun A hA => ?_
  rw [hemb.comap_apply, Measure.dirac_apply' _ (hemb.measurableSet_image.2 hA),
    Measure.dirac_apply' _ hA]
  have hiff : p.1 ∈ Subtype.val '' A ↔ p ∈ A := Subtype.val_injective.mem_set_image
  by_cases h : p ∈ A
  · simp [indicator, h, hiff.2 h]
  · simp [indicator, h, mt hiff.1 h]

/-- Endpoint identity, positivity, subprobability contraction, and the identity kernel at
equal times, all for the same `μ`-derived `κ` and `P₀`. -/
theorem terminalOperators_basic :
    (∀ σ, P₀ σ σ le_rfl =
      (LinearMap.id : BoundedBorel (EvolutionState Ω γ σ) →ₗ[ℝ]
        BoundedBorel (EvolutionState Ω γ σ))) ∧
    (∀ σ τ hστ (f : BoundedBorel (EvolutionState Ω γ τ)),
      0 ≤ f → 0 ≤ P₀ σ τ hστ f) ∧
    (∀ σ τ hστ, P₀ σ τ hστ (1 : BoundedBorel (EvolutionState Ω γ τ)) ≤
      (1 : BoundedBorel (EvolutionState Ω γ σ))) ∧
    (∀ σ, κ σ σ le_rfl =
      (ProbabilityTheory.Kernel.id : ProbabilityTheory.Kernel
        (EvolutionState Ω γ σ) (EvolutionState Ω γ σ))) := by
  refine ⟨fun σ => ?_, fun σ τ hστ f hf p => ?_, fun σ τ hστ p => ?_, fun σ => ?_⟩
  · refine LinearMap.ext fun f => BoundedBorel.ext fun p => ?_
    rw [terminalOperators_apply n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx,
      terminalFiberKernel_self n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx,
      ProbabilityTheory.Kernel.id_apply, integral_dirac' _ _ f.measurable.stronglyMeasurable]
    rfl
  · rw [BoundedBorel.zero_apply, terminalOperators_apply n hn lam Lam m L_b hlam hlamLam hm hmLb
      Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx]
    exact integral_nonneg fun x => hf x
  · rw [terminalOperators_apply n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx]
    simp
    have hmass := terminalFiberKernel_univ_le_one n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p
    rw [Measure.real]
    exact toReal_le_of_le_ofReal zero_le_one (by simpa using hmass)
  · exact terminalFiberKernel_self n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ

end EvolutionData
end

section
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

/-- The ambient master is literally the family of terminal measures, with joint measurability
supplied explicitly. -/
def constructionTerminalKernel (hJoint : Measurable (fun q : EvolutionQuery Ω γ => μ q)) :
    MovingFiberKernel Ω γ where
  master := ⟨μ, hJoint⟩
  terminal_support q := (terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q).2.1
  mass_le_one q := (terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx q).1

/-- The fiber identification follows from the identical map/comap constructions. -/
theorem constructionTerminalKernel_fiber_eq
    (hJoint : Measurable (fun q : EvolutionQuery Ω γ => μ q))
    (σ τ : ℝ) (hστ : σ ≤ τ) :
    (constructionTerminalKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx hJoint).fiberKernel
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ = κ σ τ hστ := by
  apply ProbabilityTheory.Kernel.ext
  intro p
  rw [MovingFiberKernel.fiberKernel_apply, terminalFiberKernel_apply]
  rfl

end EvolutionData
end

end HypoellipticAleksandrov.KineticAleksandrov
