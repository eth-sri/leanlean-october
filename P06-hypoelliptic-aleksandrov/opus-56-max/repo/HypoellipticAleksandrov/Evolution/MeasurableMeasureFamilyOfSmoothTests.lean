module

public import HypoellipticAleksandrov.Definitions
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
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.TerminalValue
public import HypoellipticAleksandrov.Evolution.MeasurableOfIntegralMeasurable
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.Algebra.Indicator
public import HypoellipticAleksandrov.Holder.CenteredCylinderEventuallySubsetOpen
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped CompactlySupported ENNReal NNReal Topology ContDiff ProbabilityTheory MatrixOrder

namespace KineticAleksandrovChallenge

open TopologicalSpace in
/-- Passing from a uniformly dense family to all of `C_c`: measurability of the integrals. -/
theorem measurable_integral_of_dense {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {α : Type*} [MeasurableSpace α] {P : Type*} (T : P → C_c(X, ℝ)) (ν : α → Measure X)
    [∀ a, IsFiniteMeasure (ν a)] (hmass : ∀ a, ν a univ ≤ 1)
    (hdense : ∀ f : C_c(X, ℝ), ∀ ε , 0 < ε → ∃ F, ∀ x, |T F x - f x| ≤ ε)
    (hT : ∀ F, Measurable fun a => ∫ x, T F x ∂ν a) (f : C_c(X, ℝ)) :
    Measurable fun a => ∫ x, f x ∂ν a := by
  choose F hF using fun k : ℕ => hdense f (1 / (k + 1)) (by positivity)
  refine measurable_of_tendsto_metrizable (f := fun k a => ∫ x, T (F k) x ∂ν a) (fun k => hT _)
    (tendsto_pi_nhds.2 fun a => ?_)
  have hbd : ∀ k, |∫ x, T (F k) x ∂ν a - ∫ x, f x ∂ν a| ≤ 1 / (k + 1) := by
    intro k
    rw [← integral_sub (T (F k)).integrable f.integrable]
    have := norm_integral_le_of_norm_le_const (μ := ν a)
      (f := fun x => T (F k) x - f x) (C := 1 / ((k : ℝ) + 1))
      (Filter.Eventually.of_forall fun x => by simpa using hF k x)
    have hreal : (ν a).real univ ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass a)
    calc |∫ x, (T (F k) x - f x) ∂ν a| = ‖∫ x, (T (F k) x - f x) ∂ν a‖ := (Real.norm_eq_abs _).symm
      _ ≤ _ := this
      _ ≤ _ := mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = _ := mul_one _
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Real.dist_eq]
  exact hbd k

/-- The full characterization of `terminalMeasure`. -/
theorem terminalMeasure_spec {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (q : EvolutionQuery Ω γ) :
    terminalMeasure hev q univ ≤ 1 ∧ ((terminalMeasure hev q).restrict (evolutionStateSet Ω γ q.1.2.1) = terminalMeasure hev q) ∧
    ∀ F
      hF,
      (∫ x, F x ∂(terminalMeasure hev q)) =
        terminalValue hev q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩ F hF :=
  (exists_unique_terminalMeasure hev q).choose_spec.1

/-- A measure with the characterization is the terminal measure. -/
theorem terminalMeasure_eq_of_spec {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (q : EvolutionQuery Ω γ) (μ' : Measure (EvolutionAmbientState n))
    (hmass : μ' univ ≤ 1) (hres : μ'.restrict (evolutionStateSet Ω γ q.1.2.1) = μ')
    (hint : ∀ F
      hF,
      (∫ x, F x ∂μ') = terminalValue hev q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩ F hF) :
    μ' = terminalMeasure hev q :=
  (exists_unique_terminalMeasure hev q).unique
    ⟨hmass, hres, hint⟩ (terminalMeasure_spec hev q)

/-- The terminal measure is the push-forward of the Riesz measure of the terminal functional. -/
theorem terminalMeasure_eq_map_rieszMeasure {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (q : EvolutionQuery Ω γ) :
    terminalMeasure hev q = (terminalFiberRieszMeasure hev
      q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩).map Subtype.val :=
  by
  have h := map_terminalFiberRieszMeasure_spec hev q
  exact (terminalMeasure_eq_of_spec hev q _
    h.1 h.2.1 h.2.2).symm

/-- The fiber part of the terminal measure is the Riesz measure of the terminal functional. -/
theorem comap_terminalMeasure_eq_rieszMeasure {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (q : EvolutionQuery Ω γ) :
    Measure.comap ((↑) : EvolutionState Ω γ q.1.2.1 → EvolutionAmbientState n) (terminalMeasure hev q) =
      terminalFiberRieszMeasure hev
        q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩ := by
  rw [terminalMeasure_eq_map_rieszMeasure hev q]
  exact (MeasurableEmbedding.subtype_coe (measurableSet_evolutionStateSet_of_isOpen
    (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ))).comap_map _

/-- The Riesz measure of the terminal functional is finite. -/
theorem isFiniteMeasure_terminalFiberRieszMeasure {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    IsFiniteMeasure (terminalFiberRieszMeasure hev σ τ hστ p) :=
  ⟨(terminalFiberRieszMeasure_univ_le_one hev σ τ hστ p).trans_lt
    ENNReal.one_lt_top⟩

/-- For fixed times `σ ≤ τ` the fiber measure of the terminal measure depends
measurably on the source state. -/
theorem measurable_terminalFiberMeasure {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ) :
    Measurable (fun p =>
      Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (terminalMeasure hev (evolutionQueryOfState Ω γ σ τ hστ p))) := by
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hev.hΩ
  have hfun : (fun p =>
      Measure.comap ((↑))
        (terminalMeasure hev (evolutionQueryOfState Ω γ σ τ hστ p))) = terminalFiberRieszMeasure hev σ τ hστ := by
    funext p
    exact comap_terminalMeasure_eq_rieszMeasure hev
      (evolutionQueryOfState Ω γ σ τ hστ p)
  rw [hfun]
  have := locallyCompactSpace_evolutionState (γ := γ) (τ := τ) hΩo
  have hfin := isFiniteMeasure_terminalFiberRieszMeasure hev σ τ hστ
  refine measurable_of_integral_measurable (terminalFiberRieszMeasure hev σ τ hστ) ?_
  refine measurable_integral_of_dense (terminalProbeCcLinear )
    (terminalFiberRieszMeasure hev σ τ hστ) (terminalFiberRieszMeasure_univ_le_one hev σ τ hστ)
    (fun f ε hε => exists_terminalProbe_close hΩo f ε hε) (fun F => ?_)
  have hint : (fun p => ∫ x, terminalProbeCcLinear F x ∂(terminalFiberRieszMeasure hev σ τ hστ p)) =
      fun p => terminalValue hev σ τ hστ p (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F) := by
    funext p
    rw [integral_terminalFiberRieszMeasure hev σ τ hστ p]
    exact (terminalFunctional_spec hev σ τ hστ p).2
      (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)
      (terminalProbeCcLinear F) fun x => rfl
  rw [hint]
  -- The terminal point value is continuous in the source state.
  have continuous_terminalValue_source : Continuous (fun p => terminalValue hev σ τ hστ p (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)) := by
    obtain ⟨u, hu, -, -⟩ := hev.hEx τ (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)
    have hfun : (fun p => terminalValue hev σ τ hστ p (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)) =
        fun p => u ⟨σ, p.1.1, p.1.2⟩ := by
      funext p
      exact terminalValue_eq_of_solution hev σ τ hστ p (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)
        u hu
    rw [hfun]
    exact hu.2.1.comp_continuous (KineticPoint.continuous_mk continuous_const
        (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)) (mk_mem_evolutionPastClosedCylinder hστ)
  exact (continuous_terminalValue_source).measurable

/-- The fixed-time fiber kernel `κ σ τ hστ`, defined literally as the measurable
fiber-measure function of `measurable_terminalFiberMeasure`. -/
def terminalFiberKernel {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (σ τ : ℝ) (hστ : σ ≤ τ) :
    ProbabilityTheory.Kernel (EvolutionState Ω γ σ) (EvolutionState Ω γ τ) :=
  ⟨fun p =>
      Measure.comap ((↑))
        (terminalMeasure hev (evolutionQueryOfState Ω γ σ τ hστ p)),
    measurable_terminalFiberMeasure hev σ τ hστ⟩

/-- The value of the fiber kernel at a source state. -/
theorem terminalFiberKernel_apply {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    terminalFiberKernel hev σ τ hστ p =
      Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (terminalMeasure hev (evolutionQueryOfState Ω γ σ τ hστ p)) :=
  rfl

/-- The fiber kernel has mass at most one. -/
theorem terminalFiberKernel_univ_le_one {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    terminalFiberKernel hev σ τ hστ p univ ≤ 1 := by
  rw [terminalFiberKernel_apply, (MeasurableEmbedding.subtype_coe (measurableSet_evolutionStateSet_of_isOpen
    (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ))).comap_apply,
    image_univ]
  exact (measure_mono (subset_univ _)).trans
    (terminalMeasure_spec hev
      (evolutionQueryOfState Ω γ σ τ hστ p)).1

/-- The fiber kernel is a finite kernel. -/
theorem isFiniteKernel_terminalFiberKernel {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (σ τ : ℝ) (hστ : σ ≤ τ) :
    ProbabilityTheory.IsFiniteKernel (terminalFiberKernel hev σ τ hστ) :=
  ⟨⟨1, ENNReal.one_lt_top, terminalFiberKernel_univ_le_one hev σ τ hστ⟩⟩

/-- Bounded Borel functions are integrable for finite measures. -/
theorem integrable_boundedBorel {Y : Type*} [MeasurableSpace Y] (f : BoundedBorel Y)
    (μ : Measure Y) [IsFiniteMeasure μ] : Integrable (fun y => f y) μ := by
  obtain ⟨C, -, hC⟩ := f.exists_bound
  exact Integrable.of_bound f.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun y => by simp_all)

/-- The integral of a bounded Borel function against a subprobability measure is bounded by
the bound of the function. -/
theorem abs_integral_boundedBorel_le {Y : Type*} [MeasurableSpace Y] (f : BoundedBorel Y)
    (μ : Measure Y) (hμ : μ univ ≤ 1) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, |f y| ≤ C) :
    |∫ y, f y ∂μ| ≤ C := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have hreal : μ.real univ ≤ 1 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp_all)
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => f y)
    (Filter.Eventually.of_forall fun y => by simpa using hC y)
  calc |∫ y, f y ∂μ| = ‖∫ y, f y ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ _ := this
    _ ≤ _ := mul_le_mul_of_nonneg_left hreal hC0
    _ = C := mul_one C

/-- The integral of a bounded Borel function against the fiber kernel, as a bounded Borel
function of the source state. -/
def terminalIntegralDatum {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (σ τ : ℝ) (hστ : σ ≤ τ) (f : BoundedBorel (EvolutionState Ω γ τ)) :
    BoundedBorel (EvolutionState Ω γ σ) :=
  haveI := isFiniteKernel_terminalFiberKernel hev σ τ hστ
  ⟨fun p => ∫ x, f x ∂(terminalFiberKernel hev σ τ hστ p),
    (MeasureTheory.StronglyMeasurable.integral_kernel f.measurable.stronglyMeasurable).measurable, by
    obtain ⟨C, hC0, hC⟩ := f.exists_bound
    exact ⟨C, hC0, fun p => abs_integral_boundedBorel_le f _
      (terminalFiberKernel_univ_le_one hev σ τ hστ p) hC0 hC⟩⟩

/-- The integral operator against the fiber kernel is the unique real-linear map of
bounded Borel functions with the integral formula. -/
theorem exists_unique_terminalIntegralOperator {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ) :
    ∃! T : BoundedBorel (EvolutionState Ω γ τ) →ₗ[ℝ] BoundedBorel (EvolutionState Ω γ σ),
      ∀ f p,
        T f p = ∫ x, f x ∂(terminalFiberKernel hev σ τ hστ p) := by
  have hfin := isFiniteKernel_terminalFiberKernel hev σ τ hστ
  let T : BoundedBorel (EvolutionState Ω γ τ) →ₗ[ℝ] BoundedBorel (EvolutionState Ω γ σ) :=
    { toFun := terminalIntegralDatum hev σ τ hστ
      map_add' := fun f g => BoundedBorel.ext fun p => by
        simp
        exact integral_add (integrable_boundedBorel f _) (integrable_boundedBorel g _)
      map_smul' := fun c f => BoundedBorel.ext fun p => by
        simp
        exact integral_const_mul c _ }
  exact ⟨T, fun f p => rfl, fun T' hT' => LinearMap.ext fun f => BoundedBorel.ext fun p => by
    rw [hT' f p]; rfl⟩

/-- The full family of integral operators `P₀ σ τ hστ`, chosen from the `∃!`
statements `exists_unique_terminalIntegralOperator`. -/
def terminalOperators {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) : TerminalOperatorFamily Ω γ :=
  fun σ τ hστ =>
    (exists_unique_terminalIntegralOperator hev σ τ hστ).choose

/-- The integral formula for the operators. -/
theorem terminalOperators_apply {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ)
    (f : BoundedBorel (EvolutionState Ω γ τ)) (p : EvolutionState Ω γ σ) :
    terminalOperators hev σ τ hστ f p = ∫ x, f x ∂(terminalFiberKernel hev σ τ hστ p) :=
  (exists_unique_terminalIntegralOperator hev σ τ hστ).choose_spec.1
    f p

/-- At equal times the fiber kernel is the identity kernel (Dirac characterization of the terminal
measure). -/
theorem terminalFiberKernel_self {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (σ : ℝ) :
    terminalFiberKernel hev σ σ le_rfl = ProbabilityTheory.Kernel.id := by
  refine ProbabilityTheory.Kernel.ext fun p => ?_
  -- At equal times the terminal measure is the Dirac mass at the source.
  have terminalMeasure_eq_dirac : terminalMeasure hev (evolutionQueryOfState Ω γ σ σ le_rfl p) = Measure.dirac p.1 := by
    refine (terminalMeasure_eq_of_spec hev
      (evolutionQueryOfState Ω γ σ σ le_rfl p) (Measure.dirac p.1) ?_ ?_ ?_).symm
    · simp
    · refine Measure.ext fun A hA => ?_
      show (Measure.dirac p.1).restrict (evolutionStateSet Ω γ σ) A = Measure.dirac p.1 A
      rw [Measure.dirac_apply' _ hA]
      by_cases h : p.1 ∈ A
      · simp_all
      simp_all
    · intro F hF
      rw [integral_dirac]
      -- At equal times the terminal point value is the datum itself.
      have terminalValue_self : terminalValue hev σ σ le_rfl p F hF = F p.1 := by
        obtain ⟨u, hu, -, -⟩ := hev.hEx σ F hF
        rw [terminalValue_eq_of_solution hev σ σ le_rfl p F hF
          u hu]
        exact hu.2.2.2.2.1 ⟨σ, p.1.1, p.1.2⟩ ⟨rfl, subset_closure p.2.1⟩
      exact (terminalValue_self).symm
  rw [terminalFiberKernel_apply, ProbabilityTheory.Kernel.id_apply,
    terminalMeasure_eq_dirac]
  refine Measure.ext fun A hA => ?_
  rw [(MeasurableEmbedding.subtype_coe (measurableSet_evolutionStateSet_of_isOpen (γ := γ) (τ := σ)
    (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ))).comap_apply, Measure.dirac_apply' _ hA]
  by_cases h : p ∈ A
  · simp [h]
  · simp [h]

/-- Endpoint identity, positivity, subprobability contraction, and the identity kernel at
equal times, all for the same `μ`-derived `κ` and `P₀`. -/
theorem terminalOperators_basic {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) :
    (∀ σ, terminalOperators hev σ σ le_rfl =
      LinearMap.id) ∧
    (∀ σ τ hστ f,
      0 ≤ f → 0 ≤ terminalOperators hev σ τ hστ f) ∧
    (∀ σ τ hστ, terminalOperators hev σ τ hστ 1 ≤
      1) ∧
    (∀ σ, terminalFiberKernel hev σ σ le_rfl =
      ProbabilityTheory.Kernel.id) := by
  refine ⟨fun σ => ?_, fun σ τ hστ f hf p => ?_, fun σ τ hστ p => ?_, fun σ => ?_⟩
  · refine LinearMap.ext fun f => BoundedBorel.ext fun p => ?_
    rw [terminalOperators_apply hev,
      terminalFiberKernel_self hev,
      ProbabilityTheory.Kernel.id_apply, integral_dirac' _ _ f.measurable.stronglyMeasurable]
    rfl
  · rw [BoundedBorel.zero_apply, terminalOperators_apply hev]
    exact integral_nonneg hf
  · rw [terminalOperators_apply hev]
    simp
    have hmass := terminalFiberKernel_univ_le_one hev σ τ hστ p
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp_all)
  · exact terminalFiberKernel_self hev σ

/-- The integral operator agrees with the characterized smooth terminal point value. -/
theorem terminalOperators_apply_smooth {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    terminalOperators hev σ τ hστ (terminalStateDatum F) p =
      terminalValue hev
        σ τ hστ p F hF := by
  let q := evolutionQueryOfState Ω γ σ τ hστ p
  rw [terminalOperators_apply, terminalFiberKernel_apply]
  apply (congrArg (fun ν =>
    ∫ x, terminalStateDatum F x ∂ν) (comap_terminalMeasure_eq_rieszMeasure hev q)).trans
  have hint := (terminalMeasure_spec hev q).2.2 F hF
  rwa [terminalMeasure_eq_map_rieszMeasure hev q, (MeasurableEmbedding.subtype_coe
    (measurableSet_evolutionStateSet_of_isOpen
      (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ))).integral_map] at hint

/-- One classical solution represents every evaluation of the operator family. -/
theorem terminalOperators_classical {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ u ,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      (∀ σ hστ p,
        u ⟨σ, p.1.1, p.1.2⟩ = terminalOperators hev σ τ hστ (terminalStateDatum F) p) ∧
      (∀ v ,
        IsClassicalTerminalSolution Ω γ B b τ F v →
          EqOn v u (evolutionPastClosedCylinder Ω γ τ)) := by
  obtain ⟨u, hu, _, huniq⟩ := hev.hEx τ F hF
  refine ⟨u, hu, ?_, huniq⟩
  intro σ hστ p
  rw [terminalOperators_apply_smooth]
  exact (terminalValue_eq_of_solution hev
    σ τ hστ p F hF u hu).symm

open Function in
/-- A continuous bounded function vanishing outside an open set can be cut off with
arbitrarily small error relative to any continuous positive proper weight. -/
theorem exists_smooth_cutoff_weighted_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (g W : E → ℝ) (hg : Continuous g)
    (hW : Continuous W) (hW1 : ∀ x, 1 ≤ W x)
    (hproper : ∀ R , IsCompact {x | W x ≤ R})
    (hzero : ∀ x ∉ U, g x = 0) {C ε : ℝ} (hC : ∀ x, |g x| ≤ C) (hε : 0 < ε) :
    ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, |g x - χ x * g x| ≤ ε * W x) := by
  let K := {x | ε * W x ≤ |g x|}
  have hKclosed : IsClosed K := isClosed_le (continuous_const.mul hW) hg.abs
  have hKcompact := (hproper (C / ε)).of_isClosed_subset hKclosed
    (fun x hx => (le_div_iff₀ hε).mpr (by
      grind))
  have hKU : K ⊆ U := by
    intro x hx
    by_contra hxu
    have hpos := mul_pos hε (lt_of_lt_of_le zero_lt_one (hW1 x))
    grind
  obtain ⟨χ, hχ, hc, hs, hr, hone⟩ := exists_smooth_bump_of_isCompact_subset_isOpen hKcompact hU hKU
  refine ⟨χ, hχ, hc, hs, hr, fun x => ?_⟩
  by_cases hx : x ∈ K
  · rw [hone x hx, one_mul, sub_self, abs_zero]
    exact mul_nonneg hε.le (zero_le_one.trans (hW1 x))
  · have herr : |g x| ≤ ε * W x := (not_le.mp hx).le
    calc
      |g x - χ x * g x| = |(1 - χ x) * g x| := by ring
      _ = (1 - χ x) * |g x| := by simp_all
      _ ≤ 1 * |g x| := mul_le_mul_of_nonneg_right
        (by grind) (abs_nonneg _)
      _ ≤ ε * W x := by linarith

open Function in
/-- A classical solution restricted to any earlier state slice is continuous on the
closed state fiber. -/
theorem IsClassicalTerminalSolution.continuousOn_slice
    {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    {τ r : ℝ} {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) (hrτ : r ≤ τ) :
    ContinuousOn (fun x => u ⟨r, x.1, x.2⟩)
      (closure (evolutionStateSet Ω γ r)) := by
  refine hu.2.1.comp
    (KineticPoint.continuous_mk continuous_const continuous_fst continuous_snd).continuousOn ?_
  intro x hx
  have hx' : x ∈ closure (movingDomain Ω γ r) ×ˢ univ := by
    simpa [evolutionStateSet, closure_prod_eq] using hx
  exact ⟨hrτ, hx'.1⟩

open Function in
/-- Extending an intermediate slice by zero outside its state fiber is continuous. -/
theorem IsClassicalTerminalSolution.continuous_zeroExtended_slice
    {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    {τ r : ℝ} {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) (hrτ : r ≤ τ) :
    Continuous ((evolutionStateSet Ω γ r).indicator
      (fun x => u ⟨r, x.1, x.2⟩)) := by
  apply continuous_indicator ?_ (hu.continuousOn_slice hrτ)
  intro x hx
  have hx' : x ∈ frontier (movingDomain Ω γ r) ×ˢ univ := by
    simpa [evolutionStateSet] using hx
  exact hu.2.2.2.2.2 ⟨r, x.1, x.2⟩ ⟨hrτ, hx'.1⟩

open Function in
/-- A strictly earlier slice is smooth on the open state fiber. -/
theorem IsClassicalTerminalSolution.contDiffOn_slice
    {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    {τ r : ℝ} {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) (hrτ : r < τ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => u ⟨r, x.1, x.2⟩)
      (evolutionStateSet Ω γ r) := hu.2.2.1.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
    (fun x hx => ⟨hrτ, hx.1⟩)

open Metric in
/-- Sublevel sets of the quadratic norm weight are compact in finite dimension. -/
theorem isCompact_quadratic_weight_sublevel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (R : ℝ) : IsCompact {x : E | 1 + ‖x‖ ^ 2 ≤ R} := by
  apply (isCompact_closedBall (0 : E) (|R| + 1)).of_isClosed_subset
    (isClosed_le (continuous_const.add (continuous_norm.pow 2)) continuous_const)
  intro x hx
  rw [mem_closedBall_zero_iff]
  have hn := norm_nonneg x
  have hR := le_abs_self R
  have hs := sq_nonneg (‖x‖ - 1)
  have hr := abs_nonneg R
  have hx' : 1 + ‖x‖ ^ 2 ≤ R := hx
  nlinarith only [hn, hR, hs, hr, hx']

open Metric in
/-- The quadratic ambient norm weight is bounded by the actual Euclidean state weight. -/
theorem quadratic_state_weight_le_radial {n : ℕ} (r : ℝ) (x : EvolutionAmbientState n) :
    1 + ‖x‖ ^ 2 ≤ 1 + radialSq (⟨r, x.1, x.2⟩ : KineticPoint n) := by
  have hcomponent (y : Vec n) : ‖y‖ ^ 2 ≤ vecNormSq y := by
    rw [← vecEuclideanNorm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (vecEuclideanNorm_nonneg _)).mpr
      (norm_le_vecEuclideanNorm y)
  have h₁ := hcomponent x.1
  have h₂ := hcomponent x.2
  rw [Prod.norm_def]
  dsimp only [radialSq]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]
    linarith only [h₂, vecNormSq_nonneg x.1]
  · rw [max_eq_left h]
    linarith only [h₁, vecNormSq_nonneg x.2]

open Function in
/-- A strictly earlier classical slice has smooth compact interior approximants with
an arbitrarily small Euclidean weighted error and the same uniform bound. -/
theorem IsClassicalTerminalSolution.exists_compact_slice_approximation
    {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω) {γ : ℝ → Vec n}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    {τ r C ε : ℝ} {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) (hrτ : r < τ)
    (hC0 : 0 ≤ C) (hC : ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ C)
    (hε : 0 < ε) :
    ∃ G ,
      IsSmoothCompactTerminalDatum Ω γ r G ∧ (∀ x, |G x| ≤ C) ∧
      ∀ p ∈ evolutionTerminalClosure Ω γ r,
        |u p - G (p.position, p.velocity)| ≤ ε * (1 + radialSq p) := by
  let U := evolutionStateSet Ω γ r
  let f : EvolutionAmbientState n → ℝ := fun x => u ⟨r, x.1, x.2⟩
  let g := U.indicator f
  have hU : IsOpen U := (isOpen_movingDomain hΩ r).prod isOpen_univ
  have hgb : ∀ x, |g x| ≤ C := by
    intro x
    dsimp only [g]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact hC ⟨r, x.1, x.2⟩ ⟨hrτ.le, subset_closure hx.1⟩
    simp_all
  obtain ⟨χ, hχ, hc, hs, hr, herr⟩ := exists_smooth_cutoff_weighted_error hU g
    (fun x => 1 + ‖x‖ ^ 2) (hu.continuous_zeroExtended_slice hrτ.le) (continuous_const.add (continuous_norm.pow 2))
    (fun x => le_add_of_nonneg_right (sq_nonneg _))
    isCompact_quadratic_weight_sublevel (fun x hx => indicator_of_notMem hx f) hgb hε
  have heq : (fun x => χ x * g x) = (fun x => χ x * f x) := by
    funext x
    dsimp only [g]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
    · have hz := notMem_support.mp
        (fun hxχ => hx (hs (subset_closure hxχ)))
      grind
  have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun x => χ x * g x) := by
    rw [heq]
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact hχ.contDiffAt.mul ((hu.contDiffOn_slice hrτ).contDiffAt (hU.mem_nhds (hs hx)))
    · have hz : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : (EvolutionAmbientState n) => (0 : ℝ)) x := contDiffAt_const
      apply hz.congr_of_eventuallyEq
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hx)] with y hy
      simp_all
  have hbound : ∀ x, |χ x * g x| ≤ C := by
    intro x
    rw [abs_mul, abs_of_nonneg (hr x).1]
    exact (mul_le_mul_of_nonneg_right (hr x).2 (abs_nonneg _)).trans
      (by grind)
  let G : BoundedBorel (EvolutionAmbientState n) :=
    ⟨fun x => χ x * g x, hprod.continuous.measurable, ⟨C, hC0, hbound⟩⟩
  refine ⟨G, ⟨hprod, hc.mul_right, tsupport_mul_subset_left.trans hs⟩, hbound, ?_⟩
  intro p hp
  have hgp : g (p.position, p.velocity) = u p := by
    dsimp only [g]
    by_cases hx : (p.position, p.velocity) ∈ U
    · rw [indicator_of_mem hx]
      change u ⟨r, p.position, p.velocity⟩ = u p
      congr 1
      exact KineticPoint.ext hp.1.symm rfl rfl
    · have hfr : p.position ∈ frontier (movingDomain Ω γ r) := by
        rw [(isOpen_movingDomain hΩ r).frontier_eq]
        exact ⟨hp.2, fun hy => hx ⟨hy, mem_univ _⟩⟩
      rw [indicator_of_notMem hx]
      exact (hu.2.2.2.2.2 p ⟨hp.1.trans_le hrτ.le, hp.1 ▸ hfr⟩).symm
  have hh := herr (p.position, p.velocity)
  rw [hgp] at hh
  have hw := quadratic_state_weight_le_radial r (p.position, p.velocity)
  have hpident : (⟨r, p.position, p.velocity⟩ : KineticPoint n) = p :=
    KineticPoint.ext hp.1.symm rfl rfl
  rw [hpident] at hw
  change |u p - χ (p.position, p.velocity) * g (p.position, p.velocity)| ≤ _
  rw [hgp]
  nlinarith

/-- A weighted terminal error between two classical solutions propagates to every
point of the earlier closed cylinder. The first solution may end at a later time. -/
theorem classical_intermediate_sub_le_growth
    {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
    {r τ δ : ℝ} (hrτ : r ≤ τ) (hδ : 0 ≤ δ)
    {F G : BoundedBorel (EvolutionAmbientState n)} {u v : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u)
    (hv : IsClassicalTerminalSolution Ω γ B b r G v)
    (hterm : ∀ p ∈ evolutionTerminalClosure Ω γ r,
      u p - v p ≤ δ * (1 + radialSq p)) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ r,
      u p - v p ≤ δ *
        growthBarrier (growthConstant n Lam (vecEuclideanNorm (b 0)) Lb) r p := by
  have hu' := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu
  have hv' := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b r G v).2 hv
  let cg := growthConstant n Lam (vecEuclideanNorm (b 0)) Lb
  let Φ := growthBarrier (n := n) cg r
  have hcg : 0 ≤ cg := by
    dsimp [cg, growthConstant]
    have := vecEuclideanNorm_nonneg (b 0)
    positivity
  have hΦpos (p : KineticPoint n) := (growthBarrier_pos cg r p).le
  have hΦop (p : KineticPoint n) :=
    viscousTransportedOperator_growthBarrier_le zero_le_one
      (fun t y z => (hB t y z).2) hb r p
  obtain ⟨C₁, _, hC₁⟩ := hu'.1
  obtain ⟨C₂, _, hC₂⟩ := hv'.1
  intro p₀ hp₀
  have hclosed (p : KineticPoint n) (hp : p ∈ movingClosedSlab Ω γ p₀.time r) :
      p ∈ evolutionPastClosedCylinder Ω γ r := ⟨hp.2.1, hp.2.2⟩
  have hlater (p : KineticPoint n) (hp : p ∈ movingClosedSlab Ω γ p₀.time r) :
      p ∈ evolutionPastClosedCylinder Ω γ τ := ⟨hp.2.1.trans hrτ, hp.2.2⟩
  have hopen (p : KineticPoint n) (hp : p ∈ movingActiveSlab Ω γ p₀.time r) :
      p ∈ evolutionPastOpenCylinder Ω γ r := ⟨hp.2.1, hp.2.2⟩
  have hlateopen (p : KineticPoint n) (hp : p ∈ movingActiveSlab Ω γ p₀.time r) :
      p ∈ evolutionPastOpenCylinder Ω γ τ := ⟨hp.2.1.trans_le hrτ, hp.2.2⟩
  have hureg (p : KineticPoint n) (hp : p ∈ movingActiveSlab Ω γ p₀.time r) :=
    hu'.isSliceRegularAt hΩ hγ (hlateopen p hp)
  have hvreg (p : KineticPoint n) (hp : p ∈ movingActiveSlab Ω γ p₀.time r) :=
    hv'.isSliceRegularAt hΩ hγ (hopen p hp)
  have hmax := growth_comparison hΩ hγ hlam hB hb (le_refl 0) zero_le_one
      (u := fun p => u p - v p - δ * Φ p)
    ?_ ?_ ?_ ?_ ?_ ?_ p₀ ⟨le_rfl, hp₀.1, hp₀.2⟩
  · linarith
  · refine ⟨C₁ + C₂, fun p hp => ?_⟩
    have h₁ := (abs_le.mp (hC₁ p (hlater p hp))).2
    have h₂ := (abs_le.mp (hC₂ p (hclosed p hp))).1
    have hnon := mul_nonneg hδ (hΦpos p)
    linarith
  · exact ((hu'.2.1.mono (fun p hp => hlater p hp)).sub
      (hv'.2.1.mono (fun p hp => hclosed p hp))).sub
      ((continuous_const.mul (continuous_growthBarrier cg r)).continuousOn)
  · intro p hp
    exact ((hureg p hp).sub (hvreg p hp)).sub
      ((isSliceRegularAt_growthBarrier cg r p).const_mul δ)
  · intro p hp
    rw [viscousTransportedOperator_sub ((hureg p hp).sub (hvreg p hp))
        ((isSliceRegularAt_growthBarrier cg r p).const_mul δ),
      viscousTransportedOperator_sub (hureg p hp) (hvreg p hp),
      hu'.2.2.2.1 p (hlateopen p hp), hv'.2.2.2.1 p (hopen p hp),
      viscousTransportedOperator_const_mul δ (isSliceRegularAt_growthBarrier cg r p)]
    have hnon := mul_nonpos_of_nonneg_of_nonpos hδ
      ((hΦop p).trans (neg_nonpos.mpr (hΦpos p)))
    linarith
  · intro p hp ht
    have he := hterm p ⟨ht, ht ▸ hp.2.2⟩
    have hg := one_add_radialSq_le_growthBarrier hcg hp.2.1
    nlinarith
  · intro p hp hfr
    rw [hu'.2.2.2.2.2 p ⟨hp.2.1.trans hrτ, hfr⟩,
      hv'.2.2.2.2.2 p ⟨hp.2.1, hfr⟩, sub_self]
    exact sub_nonpos.mpr (mul_nonneg hδ (hΦpos p))

/-- Absolute weighted terminal errors propagate under the same Euclidean growth barrier. -/
theorem classical_intermediate_abs_sub_le_growth
    {n : ℕ} {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
    {r τ δ : ℝ} (hrτ : r ≤ τ) (hδ : 0 ≤ δ)
    {F G : BoundedBorel (EvolutionAmbientState n)} {u v : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u)
    (hv : IsClassicalTerminalSolution Ω γ B b r G v)
    (hterm : ∀ p ∈ evolutionTerminalClosure Ω γ r,
      |u p - v p| ≤ δ * (1 + radialSq p)) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ r,
      |u p - v p| ≤ δ *
        growthBarrier (growthConstant n Lam (vecEuclideanNorm (b 0)) Lb) r p := by
  have hupper := classical_intermediate_sub_le_growth hΩ hγ hlam hB hb hrτ hδ hu hv
    (fun p hp => (le_abs_self _).trans (hterm p hp))
  have hlower := classical_intermediate_sub_le_growth hΩ hγ hlam hB hb hrτ hδ
    (hu.smul hΩ hγ (-1)) (hv.smul hΩ hγ (-1)) (fun p hp => by
      grind)
  grind

/-- The terminal integral operators compose on smooth compact terminal data. -/
theorem terminalOperators_comp_smooth {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    terminalOperators hev σ τ (hσr.trans hrτ) (terminalStateDatum F) =
      terminalOperators hev σ r hσr (terminalOperators hev r τ hrτ (terminalStateDatum F)) := by
  have hself (t : ℝ) := (terminalOperators_basic hev).1 t
  by_cases heq : r = τ
  · subst τ
    rw [hself]
    rfl
  have hrt := lt_of_le_of_ne hrτ heq
  obtain ⟨C, hC0, hCF⟩ := F.exists_bound
  obtain ⟨u, hu, hCu, _⟩ := hev.hEx τ F hF
  have hC := hCu C hC0 hCF
  have hrep (s : ℝ) (hst : s ≤ τ) (p : EvolutionState Ω γ s) :
      terminalOperators hev s τ hst (terminalStateDatum F) p = u ⟨s, p.1.1, p.1.2⟩ := by
    rw [terminalOperators_apply_smooth]
    exact terminalValue_eq_of_solution hev
      s τ hst p F hF u hu
  let ε : ℕ → ℝ := fun j => 1 / (j + 1)
  have hε (j : ℕ) : 0 < ε j := by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (j : ℕ) := hu.exists_compact_slice_approximation
    (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ) hrt hC0 hC (hε j)
  choose G hG hGC hGerr using hex
  have hvex (j : ℕ) := hev.hEx r (G j) (hG j)
  choose v hv hvbound hvuniq using hvex
  have herr (j : ℕ) (p : KineticPoint n) (hp : p ∈ evolutionPastClosedCylinder Ω γ r) :
      |u p - v j p| ≤ ε j *
        growthBarrier (growthConstant n Lam (vecEuclideanNorm (b 0)) L_b) r p := by
    apply classical_intermediate_abs_sub_le_growth
      (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ) hev.hγ.1 hev.hlam hev.hB_ell hev.hb_lipschitz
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
    simpa using hεlim.mul_const
      (growthBarrier (growthConstant n Lam (vecEuclideanNorm (b 0)) L_b)
        r ⟨σ, p.1.1, p.1.2⟩)
  have hpoint (x : EvolutionState Ω γ r) :
      Tendsto (fun j => G j x.1) atTop (𝓝 (u ⟨r, x.1.1, x.1.2⟩)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs, abs_sub_comm]
    apply squeeze_zero (fun j => abs_nonneg _)
      (fun j => hGerr j ⟨r, x.1.1, x.1.2⟩ ⟨rfl, subset_closure x.2.1⟩)
    simpa using hεlim.mul_const
      (1 + radialSq ⟨r, x.1.1, x.1.2⟩)
  have := isFiniteKernel_terminalFiberKernel hev σ r hσr
  have hint := tendsto_integral_of_dominated_convergence (μ := terminalFiberKernel hev σ r hσr p)
    (fun _ => C)
    (fun j => ((G j).measurable.comp measurable_subtype_coe).aestronglyMeasurable)
    (integrable_const C)
    (fun j => Eventually.of_forall fun x => by
      simpa using hGC j x.1)
    (Eventually.of_forall hpoint)
  have hlim : Tendsto (fun j => v j ⟨σ, p.1.1, p.1.2⟩) atTop
      (𝓝 (∫ x , u ⟨r, x.1.1, x.1.2⟩ ∂(terminalFiberKernel hev σ r hσr p))) := by
    have heval (j : ℕ) : v j ⟨σ, p.1.1, p.1.2⟩ =
        ∫ x , G j x.1 ∂(terminalFiberKernel hev σ r hσr p) := by
      rw [← terminalValue_eq_of_solution hev
        σ r hσr p (G j) (hG j) (v j) (hv j), ← terminalOperators_apply_smooth,
        terminalOperators_apply]
      rfl
    simpa only [heval, Function.comp_apply] using hint
  rw [hrep, terminalOperators_apply]
  have heq := tendsto_nhds_unique hvalues hlim
  exact heq.trans (integral_congr_ae (Eventually.of_forall fun x => (hrep r hrτ x).symm))

/-- The terminal fiber kernels satisfy pointwise composition. -/
theorem terminalFiberKernel_comp {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) :
    terminalFiberKernel hev σ τ (hσr.trans hrτ) = terminalFiberKernel hev r τ hrτ ∘ₖ (terminalFiberKernel hev) σ r hσr := by
  have := isFiniteKernel_terminalFiberKernel hev σ r hσr
  have := isFiniteKernel_terminalFiberKernel hev r τ hrτ
  apply ProbabilityTheory.Kernel.ext
  intro p
  let q := evolutionQueryOfState Ω γ σ τ (hσr.trans hrτ) p
  let ν := (terminalFiberKernel hev r τ hrτ ∘ₖ (terminalFiberKernel hev) σ r hσr) p
  let νa := ν.map ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
  have hmass : νa univ ≤ 1 := by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
    rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    calc
      (∫⁻ x, terminalFiberKernel hev r τ hrτ x univ ∂(terminalFiberKernel hev σ r hσr p)) ≤ ∫⁻ _x, 1 ∂(terminalFiberKernel hev σ r hσr p) :=
        lintegral_mono (terminalFiberKernel_univ_le_one hev r τ hrτ)
      _ = terminalFiberKernel hev σ r hσr p univ := by rw [lintegral_const, one_mul]
      _ ≤ 1 := terminalFiberKernel_univ_le_one hev σ r hσr p
  have hint (F : BoundedBorel (EvolutionAmbientState n))
      (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
      (∫ x, F x ∂νa) = terminalValue hev
        σ τ (hσr.trans hrτ) p F hF := by
    rw [(MeasurableEmbedding.subtype_coe
      (measurableSet_evolutionStateSet_of_isOpen
        (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ))).integral_map]
    change (∫ x, terminalStateDatum F x ∂((terminalFiberKernel hev r τ hrτ ∘ₖ (terminalFiberKernel hev) σ r hσr) p)) = _
    rw [ProbabilityTheory.Kernel.integral_comp (integrable_boundedBorel (terminalStateDatum F) _)]
    simp_rw [← terminalOperators_apply]
    rw [← congrArg (fun f => f p)
      (terminalOperators_comp_smooth hev
        σ r τ hσr hrτ F hF)]
    exact terminalOperators_apply_smooth hev
      σ τ (hσr.trans hrτ) p F hF
  have hev.hm := congrArg (Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)) (terminalMeasure_eq_of_spec hev
    q νa hmass (map_subtype_val_restrict (measurableSet_evolutionStateSet_of_isOpen
      (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ)) ν) hint)
  rw [(MeasurableEmbedding.subtype_coe
    (measurableSet_evolutionStateSet_of_isOpen
      (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ))).comap_map] at hev.hm
  exact hev.hm.symm

/-- The terminal operators compose on every bounded Borel datum. -/
theorem terminalOperators_comp {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) :
    terminalOperators hev σ τ (hσr.trans hrτ) = (terminalOperators hev σ r hσr).comp (terminalOperators hev r τ hrτ) := by
  have := isFiniteKernel_terminalFiberKernel hev σ r hσr
  have := isFiniteKernel_terminalFiberKernel hev r τ hrτ
  apply LinearMap.ext
  intro f
  apply BoundedBorel.ext
  intro p
  rw [terminalOperators_apply, terminalFiberKernel_comp hev σ r τ hσr hrτ,
    ProbabilityTheory.Kernel.integral_comp (integrable_boundedBorel f _)]
  change _ = terminalOperators hev σ r hσr (terminalOperators hev r τ hrτ f) p
  rw [terminalOperators_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    (terminalOperators_apply hev
      r τ hrτ f x).symm)

/-- Ambient smooth compact probes are uniformly dense in continuous compact probes. -/
theorem exists_smooth_compact_probe_close
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : C_c(E, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : C_c(E, ℝ), ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x, |g x - f x| ≤ ε := by
  let fu := f.comp (Homeomorph.Set.univ E).toCocompactMap
  obtain ⟨φ, hφ, hc, _, hclose⟩ := exists_smooth_compactSupport_close isOpen_univ fu ε hε
  let g : C_c(E, ℝ) := ⟨⟨φ, hφ.continuous⟩, hc⟩
  exact ⟨g, hφ, fun x => hclose ⟨x, mem_univ _⟩⟩

/-- A subprobability measure family is Borel when all ambient smooth compact probe
integrals are Borel. This uses the dense-probe and measure measurability APIs. -/
theorem measurable_measure_family_of_smooth_tests
    {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace α]
    (ν : α → Measure E) [∀ a, IsFiniteMeasure (ν a)] (hmass : ∀ a, ν a univ ≤ 1)
    (H : ∀ f : C_c(E, ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      Measurable (fun a => ∫ x, f x ∂ν a)) : Measurable ν := by
  let P := {f : C_c(E, ℝ) // ContDiff ℝ (⊤ : ℕ∞) f}
  apply measurable_of_integral_measurable ν
  apply measurable_integral_of_dense (T := fun f : P => f.1) ν hmass
  · intro f ε hε
    obtain ⟨g, hg, hclose⟩ := exists_smooth_compact_probe_close f ε hε
    tauto
  grind

end KineticAleksandrovChallenge
