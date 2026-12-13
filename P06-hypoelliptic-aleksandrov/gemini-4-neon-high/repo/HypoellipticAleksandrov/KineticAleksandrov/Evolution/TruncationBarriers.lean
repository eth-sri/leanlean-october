module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.AssemblyKernel
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TranslationCovarianceSolution
public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriersTerminal
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set

section
open MeasureTheory
open scoped ENNReal ProbabilityTheory
section Outside

variable {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ}

/-- The transported-coordinate shift of a fiber state is Borel. -/
theorem measurable_evolutionStateShift' (σ : ℝ) (h : Vec n) :
    Measurable (evolutionStateShift Ω γ σ h) :=
  ((measurable_ambientShift h).comp measurable_subtype_coe).subtype_mk

/-- The preimage of the terminal fiber under the ambient shift is the terminal fiber. -/
theorem preimage_ambientShift_evolutionStateSet (h : Vec n) :
    evolutionAmbientStateShift h ⁻¹' evolutionStateSet Ω γ τ = evolutionStateSet Ω γ τ := by
  ext x
  simp only [evolutionStateSet, evolutionAmbientStateShift, mem_preimage, mem_prod, mem_univ,
    and_true]

/-- Pulling back along the fiber inclusion intertwines the ambient and the fiber shift. -/
theorem comap_map_ambientShift (hU : MeasurableSet (evolutionStateSet Ω γ τ))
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
  ext x
  constructor
  · rintro ⟨a, ha, hax⟩
    have hxU : x ∈ evolutionStateSet Ω γ τ := by
      have : evolutionAmbientStateShift h x ∈ evolutionStateSet Ω γ τ := hax ▸ a.2
      rwa [← mem_preimage, preimage_ambientShift_evolutionStateSet] at this
    refine ⟨⟨x, hxU⟩, ?_, rfl⟩
    show evolutionStateShift Ω γ τ h ⟨x, hxU⟩ ∈ A
    have : evolutionStateShift Ω γ τ h ⟨x, hxU⟩ = a := Subtype.ext hax.symm
    rwa [this]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨evolutionStateShift Ω γ τ h a, ha, rfl⟩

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
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The terminal point value is invariant under shifting the transported coordinate of both the
source and the datum. -/
theorem terminalValue_shift
    (hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z')
    (σ τ : ℝ) (hστ : σ ≤ τ) (h : Vec n) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    S σ τ hστ p (terminalDatumShift h F) (hF.shift h) =
      S σ τ hστ (evolutionStateShift Ω γ σ h p) F hF := by
  obtain ⟨u, hu, hu'⟩ := terminalValue_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ
    (evolutionStateShift Ω γ σ h p) F hF
  rw [terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p _
    (hF.shift h) _ (hu.velocityShift hBz h), ← hu']
  rfl

/-- The ambient push-forward of the terminal measure along the shift of the transported coordinate
is the terminal measure of the shifted source. -/
theorem terminalMeasure_shift
    (hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z')
    (σ τ : ℝ) (hστ : σ ≤ τ) (h : Vec n) (p : EvolutionState Ω γ σ) :
    (μ (evolutionQueryOfState Ω γ σ τ hστ p)).map (evolutionAmbientStateShift h) =
      μ (evolutionQueryOfState Ω γ σ τ hστ (evolutionStateShift Ω γ σ h p)) := by
  have hspec := terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    (evolutionQueryOfState Ω γ σ τ hστ p)
  have hsh := measurable_ambientShift (n := n) h
  have hU := measurableSet_evolutionStateSet_of_isOpen (γ := γ) (τ := τ)
    (isOpen_of_isAdmissibleEvolutionDomain hΩ)
  refine terminalMeasure_eq_of_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    (evolutionQueryOfState Ω γ σ τ hστ (evolutionStateShift Ω γ σ h p)) _ ?_ ?_ ?_
  · rw [Measure.map_apply hsh MeasurableSet.univ, preimage_univ]
    exact hspec.1
  · show ((μ (evolutionQueryOfState Ω γ σ τ hστ p)).map (evolutionAmbientStateShift h)).restrict
        (evolutionStateSet Ω γ τ) = _
    rw [Measure.restrict_map hsh hU, preimage_ambientShift_evolutionStateSet]
    exact congrArg (fun ν => ν.map (evolutionAmbientStateShift h)) hspec.2.1
  · intro F hF
    rw [integral_map hsh.aemeasurable F.measurable.aestronglyMeasurable]
    exact (hspec.2.2 (terminalDatumShift h F) (hF.shift h)).trans
      (terminalValue_shift n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx hBz
        σ τ hστ h p F hF)

/-- Translation covariance at the level of the fixed-time fiber kernel `κ`: the pushforward of `κ σ
τ p` under the transported-coordinate shift is `κ σ τ` of the shifted source. -/
theorem terminalFiberKernel_translation
    (hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z')
    (σ τ : ℝ) (hστ : σ ≤ τ) (h : Vec n) (p : EvolutionState Ω γ σ) :
    Measure.map (evolutionStateShift Ω γ τ h) (κ σ τ hστ p) =
      κ σ τ hστ (evolutionStateShift Ω γ σ h p) := by
  have hU := measurableSet_evolutionStateSet_of_isOpen (γ := γ) (τ := τ)
    (isOpen_of_isAdmissibleEvolutionDomain hΩ)
  rw [terminalFiberKernel_apply, terminalFiberKernel_apply,
    ← terminalMeasure_shift n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx hBz σ τ hστ h p,
    comap_map_ambientShift hU]

/-- Translation covariance for every moving fiber kernel `K` whose master measures are the
terminal measures `μ q`; the master kernel `K₀` is such a kernel by definition. -/
theorem terminalKernel_translation_of_master_eq
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = μ q)
    (hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z')
    (σ τ : ℝ) (hστ : σ ≤ τ) (h : Vec n) (p : EvolutionState Ω γ σ) :
    Measure.map (evolutionStateShift Ω γ τ h)
      (K.fiberKernel (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ p) =
    K.fiberKernel (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
      σ τ hστ (evolutionStateShift Ω γ σ h p) := by
  rw [MovingFiberKernel.fiberKernel_apply, MovingFiberKernel.fiberKernel_apply, hK, hK]
  exact terminalFiberKernel_translation n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx hBz σ τ hστ h p

end EvolutionData
end

section
open MeasureTheory
open scoped ENNReal ProbabilityTheory
section Outside

variable {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n}
  (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)

/-- The scalar marginal kernel has mass at most one. -/
theorem parabolicMarginalKernel_univ_le_one (σ τ : ℝ) (hστ : σ ≤ τ)
    (y : EvolutionPosition Ω γ σ) : parabolicMarginalKernel K hΩ σ τ hστ y univ ≤ 1 := by
  rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ τ),
    Measure.map_apply (MovingFiberKernel.measurable_firstPosition Ω γ τ) MeasurableSet.univ,
    preimage_univ]
  exact K.fiberKernel_mass_le_one hΩ σ τ hστ _

/-- The scalar marginal kernel is a finite kernel. -/
theorem isFiniteKernel_parabolicMarginalKernel (σ τ : ℝ) (hστ : σ ≤ τ) :
    ProbabilityTheory.IsFiniteKernel (parabolicMarginalKernel K hΩ σ τ hστ) :=
  ⟨⟨1, ENNReal.one_lt_top, fun y => parabolicMarginalKernel_univ_le_one K hΩ σ τ hστ y⟩⟩

/-- The integral of a bounded Borel function against the scalar marginal kernel, as a bounded
Borel function of the source position. -/
def marginalIntegralDatum (σ τ : ℝ) (hστ : σ ≤ τ) (f : BoundedBorel (EvolutionPosition Ω γ τ)) :
    BoundedBorel (EvolutionPosition Ω γ σ) :=
  haveI := isFiniteKernel_parabolicMarginalKernel K hΩ σ τ hστ
  ⟨fun y => ∫ y', f y' ∂(parabolicMarginalKernel K hΩ σ τ hστ y),
    (StronglyMeasurable.integral_kernel f.measurable.stronglyMeasurable :
      StronglyMeasurable fun y => ∫ y', f y' ∂(parabolicMarginalKernel K hΩ σ τ hστ y)).measurable,
    by
      obtain ⟨C, hC0, hC⟩ := f.exists_bound
      exact ⟨C, hC0, fun y => abs_integral_boundedBorel_le f _
        (parabolicMarginalKernel_univ_le_one K hΩ σ τ hστ y) hC0 hC⟩⟩

/-- Evaluation of `marginalIntegralDatum`. -/
theorem marginalIntegralDatum_apply (σ τ : ℝ) (hστ : σ ≤ τ)
    (f : BoundedBorel (EvolutionPosition Ω γ τ)) (y : EvolutionPosition Ω γ σ) :
    marginalIntegralDatum K hΩ σ τ hστ f y =
      ∫ y', f y' ∂(parabolicMarginalKernel K hΩ σ τ hστ y) :=
  rfl

/-- The integral operator against the scalar marginal kernel is the unique real-linear
map of bounded Borel functions with the integral formula. -/
theorem exists_unique_marginalIntegralOperator (σ τ : ℝ) (hστ : σ ≤ τ) :
    ∃! T : BoundedBorel (EvolutionPosition Ω γ τ) →ₗ[ℝ] BoundedBorel (EvolutionPosition Ω γ σ),
      ∀ (f : BoundedBorel (EvolutionPosition Ω γ τ)) (y : EvolutionPosition Ω γ σ),
        T f y = ∫ y', f y' ∂(parabolicMarginalKernel K hΩ σ τ hστ y) := by
  let T : BoundedBorel (EvolutionPosition Ω γ τ) →ₗ[ℝ] BoundedBorel (EvolutionPosition Ω γ σ) :=
    { toFun := marginalIntegralDatum K hΩ σ τ hστ
      map_add' := fun f g => BoundedBorel.ext fun y => by
        simp only [marginalIntegralDatum_apply, BoundedBorel.add_apply]
        have := isFiniteKernel_parabolicMarginalKernel K hΩ σ τ hστ
        exact integral_add (integrable_boundedBorel f _) (integrable_boundedBorel g _)
      map_smul' := fun c f => BoundedBorel.ext fun y => by
        simp only [marginalIntegralDatum_apply, BoundedBorel.smul_apply, RingHom.id_apply,
          smul_eq_mul]
        exact integral_const_mul c _ }
  refine ⟨T, fun f y => rfl, fun T' hT' => ?_⟩
  exact LinearMap.ext fun f => BoundedBorel.ext fun y => by
    rw [hT' f y]; rfl

/-- The family `Q₀` of scalar marginal integral operators, chosen from the `∃!`
statements `exists_unique_marginalIntegralOperator`. -/
def marginalOperators : ParabolicOperatorFamily Ω γ :=
  fun σ τ hστ => (exists_unique_marginalIntegralOperator K hΩ σ τ hστ).choose

/-- The integral formula for the marginal operators. -/
theorem marginalOperators_apply (σ τ : ℝ) (hστ : σ ≤ τ)
    (f : BoundedBorel (EvolutionPosition Ω γ τ)) (y : EvolutionPosition Ω γ σ) :
    marginalOperators K hΩ σ τ hστ f y =
      ∫ y', f y' ∂(parabolicMarginalKernel K hΩ σ τ hστ y) :=
  (exists_unique_marginalIntegralOperator K hΩ σ τ hστ).choose_spec.1 f y

/-- The marginal operators are positive. -/
theorem marginalOperators_nonneg (σ τ : ℝ) (hστ : σ ≤ τ)
    (f : BoundedBorel (EvolutionPosition Ω γ τ)) (hf : 0 ≤ f) :
    0 ≤ marginalOperators K hΩ σ τ hστ f := fun y => by
  rw [BoundedBorel.zero_apply, marginalOperators_apply]
  exact integral_nonneg fun x => hf x

/-- The marginal operators are contractions on the constant one. -/
theorem marginalOperators_one_le (σ τ : ℝ) (hστ : σ ≤ τ) :
    marginalOperators K hΩ σ τ hστ (1 : BoundedBorel (EvolutionPosition Ω γ τ)) ≤
      (1 : BoundedBorel (EvolutionPosition Ω γ σ)) := fun y => by
  rw [marginalOperators_apply]
  simp only [BoundedBorel.one_apply, integral_const, smul_eq_mul, mul_one]
  have hmass := parabolicMarginalKernel_univ_le_one K hΩ σ τ hστ y
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass)

/-- The lift of a parabolic query to the kinetic query with transported source `0`. -/
def parabolicQueryLift (q : ParabolicEvolutionQuery Ω γ) : EvolutionQuery Ω γ :=
  evolutionQueryOfState Ω γ q.1.1 q.1.2.1 q.property.1
    (positionStateZero Ω γ q.1.1 (parabolicQuerySource q))

/-- The parabolic query lift is measurable. -/
theorem measurable_parabolicQueryLift : Measurable (parabolicQueryLift (Ω := Ω) (γ := γ)) := by
  apply Measurable.subtype_mk
  show Measurable fun q : ParabolicEvolutionQuery Ω γ =>
    ((q.1.1, (q.1.2.1, (q.1.2.2, (0 : Vec n)))) : RawEvolutionQuery n)
  fun_prop

/-- The ambient marginal measure is the first marginal of the master measure at the lifted query. -/
theorem parabolicMarginalAmbientMeasure_eq (q : ParabolicEvolutionQuery Ω γ) :
    parabolicMarginalAmbientMeasure K hΩ q = K.firstMarginal (parabolicQueryLift q) := by
  rw [parabolicMarginalAmbientMeasure, parabolicMarginalKernel_apply,
    MovingFiberKernel.map_fiberFirstMarginal_eq_firstMarginal]
  rfl

/-- Constrained joint measurability of the ambient marginal measure: the evaluation on
a Borel set is measurable in the parabolic query (no hypothesis on `B`). -/
theorem measurable_parabolicMarginalAmbientMeasure (E : Set (Vec n)) (hE : MeasurableSet E) :
    Measurable (fun q : ParabolicEvolutionQuery Ω γ =>
      parabolicMarginalAmbientMeasure K hΩ q E) := by
  have h : (fun q : ParabolicEvolutionQuery Ω γ => parabolicMarginalAmbientMeasure K hΩ q E) =
      fun q => K.master (parabolicQueryLift q) {p | p.1 ∈ E} := by
    funext q
    rw [parabolicMarginalAmbientMeasure_eq, MovingFiberKernel.firstMarginal_apply _ _ _ hE]
  rw [h]
  exact (K.master.measurable_coe (measurable_fst hE)).comp measurable_parabolicQueryLift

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

/-- **Marginal independence** (Proposition 2.1, first clause), for every moving fiber kernel `K`
whose master measures are the terminal measures `μ q`.  If `B` does not depend on the transported
coordinate, the zero-`z` pullback of the first marginal equals the first marginal at every
transported coordinate `z` of the source. -/
theorem parabolicMarginalKernel_eq_fiberFirstMarginal_of_master_eq
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = μ q)
    (hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z')
    (σ τ : ℝ) (hστ : σ ≤ τ) (y : EvolutionPosition Ω γ σ) (z : Vec n) :
    parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ y =
      K.fiberFirstMarginal (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
        σ τ hστ (evolutionStateOfPosition Ω γ σ y z) := by
  have hs : evolutionStateOfPosition Ω γ σ y z =
      evolutionStateShift Ω γ σ z (positionStateZero Ω γ σ y) :=
    Subtype.ext (Prod.ext rfl (zero_add z).symm)
  have hfs : ∀ (p : EvolutionState Ω γ τ) (h : Vec n),
      MovingFiberKernel.firstPosition Ω γ τ (evolutionStateShift Ω γ τ h p) =
        MovingFiberKernel.firstPosition Ω γ τ p := fun p h => rfl
  rw [parabolicMarginalKernel_apply, hs, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ τ),
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ τ),
    ← terminalKernel_translation_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK hBz σ τ hστ z,
    Measure.map_map (MovingFiberKernel.measurable_firstPosition Ω γ τ)
      (measurable_evolutionStateShift' τ z)]
  congr 1

end EvolutionData
end

section
open Filter
open scoped Topology MatrixOrder
section
variable {n : ℕ}

/-- The moving domain over the whole space is the whole space. -/
theorem movingDomain_univ (γ : ℝ → Vec n) (σ : ℝ) :
    movingDomain (univ : Set (Vec n)) γ σ = univ := by
  ext y
  simp [mem_movingDomain_iff]

/-- Over the whole space the viscous classical-solution predicate does not depend on the curve. -/
theorem isClassicalViscousTerminalSolution_univ_curve_congr (γ γ' : ℝ → Vec n)
    (B : FullKineticCoefficient n) (b : Vec n → Vec n) (ε τ : ℝ)
    (F : BoundedBorel (EvolutionAmbientState n)) (u : KineticPoint n → ℝ) :
    IsClassicalViscousTerminalSolution (univ : Set (Vec n)) γ B b ε τ F u ↔
      IsClassicalViscousTerminalSolution (univ : Set (Vec n)) γ' B b ε τ F u := by
  simp only [IsClassicalViscousTerminalSolution, evolutionPastClosedCylinder,
    evolutionPastInteriorRaw, evolutionPastOpenCylinder, evolutionTerminalClosure,
    evolutionLateralFrontier, movingDomain_univ]

/-- Over the whole space the closed moving slab does not depend on the curve. -/
theorem movingClosedSlab_univ_curve_congr (γ γ' : ℝ → Vec n) (a τ : ℝ) :
    movingClosedSlab (univ : Set (Vec n)) γ a τ =
      movingClosedSlab (univ : Set (Vec n)) γ' a τ := by
  simp only [movingClosedSlab, movingDomain_univ]

/-- **Two barriers** (companion paper, (A.1), `Ω = ℝⁿ`).  Whole-space terminal comparison on a
finite slab: `|u_ε - F| ≤ (τ - σ) M` wherever `|L_ε F| ≤ M` on the slab.  There is no lateral
clause. -/
theorem wholeSpace_terminalDatum_bound {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    {lam Lam : ℝ} (hlam : 0 < lam) {B : FullKineticCoefficient n}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ} {b : Vec n → Vec n}
    (hb : HasEuclideanLipschitzDrift Lb b)
    (hwhole : Ω = univ) (a τ : ℝ) (haτ : a < τ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F)
    (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ p ∈ movingClosedSlab Ω γ a τ,
      |viscousTransportedOperator B b ε
        (fun q => F (q.position, q.velocity)) p| ≤ M)
    (u : KineticPoint n → ℝ)
    (hu : IsClassicalViscousTerminalSolution Ω γ B b ε τ F u) :
    ∀ p ∈ movingClosedSlab Ω γ a τ,
      |u p - F (p.position, p.velocity)| ≤ (τ - p.time) * M := by
  subst hwhole
  obtain ⟨FB, -, hFB⟩ := F.exists_bound
  have hu0 := (isClassicalViscousTerminalSolution_univ_curve_congr γ (fun _ => 0) B b ε τ F u).mp hu
  have hS := movingClosedSlab_univ_curve_congr (n := n) γ (fun _ => 0) a τ
  have hfr : ∀ q : KineticPoint n,
      q.position ∉ frontier (movingDomain (univ : Set (Vec n)) (fun _ => 0) q.time) := by
    intro q
    rw [movingDomain_univ, frontier_univ]
    exact notMem_empty _
  rw [hS]
  exact classical_sub_terminalDatum_le_core_of_slab isOpen_univ continuous_const hlam hB hb hε
    hε1 hF.1 hFB (a := a) (by rw [hS] at hM; exact hM) hu0 (fun q _ hq => absurd hq (hfr q))
end

end

end HypoellipticAleksandrov.KineticAleksandrov
