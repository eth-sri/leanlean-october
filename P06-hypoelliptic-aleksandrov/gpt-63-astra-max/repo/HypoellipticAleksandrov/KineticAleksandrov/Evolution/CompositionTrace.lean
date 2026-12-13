module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.DomainDomination
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.FourierKernelsVariation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.Algebra.Indicator
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Measurability of a family of finite measures from its integrals against `C_c`

Outside-context measure theory for Let `X` be a second countable, locally compact,
pseudometrizable Borel space and `ν : α → Measure X` a measurable-space-indexed family of
subprobability measures.  If `a ↦ ∫ f dν a` is measurable for every `f` in a uniformly dense
family of `C_c(X, ℝ)`, then `ν` is measurable.  The proof passes successively to all of
`C_c`, to bounded continuous functions (cutoff and dominated convergence), to measures of closed
sets (`HasOuterApproxClosed`), and finally to all measurable sets by the π-λ theorem.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped CompactlySupported ENNReal NNReal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

variable {α : Type*} [MeasurableSpace α]

/-- Passing from `C_c` to bounded continuous functions: measurability of the integrals. -/
theorem measurable_integral_of_continuous_bounded (ν : α → Measure X)
    [∀ a, IsFiniteMeasure (ν a)]
    (H : ∀ f : C_c(X, ℝ), Measurable fun a => ∫ x, f x ∂ν a)
    h (hc : Continuous h) (M : ℝ) (hM : ∀ x, |h x| ≤ M) :
    Measurable fun a => ∫ x, h x ∂ν a := by
  obtain ⟨φ, hφ01, hφlim⟩ :
    ∃ φ : ℕ → C_c(X, ℝ), (∀ j x, 0 ≤ φ j x ∧ φ j x ≤ 1) ∧
    ∀ x, Tendsto (φ · x) atTop (𝓝 1) := by
    let K := CompactExhaustion.choice X
    have hex := fun j =>
      exists_continuousMap_one_of_isCompact_subset_isOpen (K.isCompact j) isOpen_interior
        (K.subset_interior_succ j)
    choose f hf1 hfc hfs hf01 using hex
    refine ⟨fun j => ⟨f j, hfc j⟩, hf01, fun x => ?_⟩
    obtain ⟨J, hJ⟩ : ∃ J, x ∈ K J := by
      have : x ∈ ⋃ J, K J := by rw [K.iUnion_eq]; trivial
      simpa using this
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop J] with j hj
    exact (hf1 j (K.subset hj hJ)).symm
  let g : ℕ → C_c(X, ℝ) := fun j =>
    ⟨⟨fun x => h x * φ j x, hc.mul (φ j).continuous⟩, (φ j).hasCompactSupport.mul_left⟩
  refine measurable_of_tendsto_metrizable (fun j => H (g j))
    (tendsto_pi_nhds.2 fun a => ?_)
  refine tendsto_integral_of_dominated_convergence (fun _ => |M|)
    (fun j => (g j).continuous.aestronglyMeasurable) (integrable_const _) (fun j => ?_) ?_
  · refine Filter.Eventually.of_forall fun x => ?_
    show ‖h x * φ j x‖ ≤ |M|
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hφ01 j x).1]
    calc |h x| * φ j x ≤ |M| * 1 :=
          mul_le_mul ((hM x).trans (le_abs_self M)) (hφ01 j x).2 (hφ01 j x).1 (abs_nonneg M)
      _ = |M| := mul_one _
  · refine Filter.Eventually.of_forall fun x => ?_
    have := (hφlim x).const_mul (h x)
    rw [mul_one] at this
    exact this

section
variable [PseudoMetrizableSpace X] (ν : α → Measure X) [∀ a, IsFiniteMeasure (ν a)]
  (H : ∀ f : C_c(X, ℝ), Measurable fun a => ∫ x, f x ∂ν a)
include H

/-- Measurability of the measures of closed sets. -/
theorem measurable_measure_closed
    {C} (hC : IsClosed C) : Measurable fun a => ν a C := by
  refine measurable_of_tendsto_metrizable
    (fun n => ?_) (tendsto_pi_nhds.2 (fun a => HasOuterApproxClosed.tendsto_lintegral_apprSeq hC (ν a)))
  have hcont : Continuous fun x => ((hC.apprSeq n x : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (hC.apprSeq n).continuous
  have heq : ∀ a, ∫⁻ x, (hC.apprSeq n x) ∂ν a =
      ENNReal.ofReal (∫ x, (hC.apprSeq n x) ∂ν a) := by
    intro a
    rw [ofReal_integral_eq_lintegral_ofReal]
    · simp
    · exact (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, NNReal.abs_eq]
          exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hC n x)
    · exact Filter.Eventually.of_forall fun x => NNReal.coe_nonneg _
  simp_rw [heq]
  exact (measurable_integral_of_continuous_bounded ν H _ hcont 1 fun x => by
    rw [NNReal.abs_eq]; exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hC n x).ennreal_ofReal

/-- A subprobability-kernel-shaped family is measurable once all `C_c` integrals are. -/
theorem measurable_of_integral_measurable : Measurable ν := by
  refine Measurable.measure_of_isPiSystem ?_ isPiSystem_isClosed
    (fun s ↦ measurable_measure_closed ν H) (measurable_measure_closed ν H isClosed_univ)
  rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]

end

/-- Passing from a uniformly dense family to all of `C_c`: measurability of the integrals. -/
theorem measurable_integral_of_dense {P : Type*} (T : P → C_c(X, ℝ)) (ν : α → Measure X)
    [∀ a, IsFiniteMeasure (ν a)] (hmass : ∀ a, ν a univ ≤ 1)
    (hdense : ∀ f : C_c(X, ℝ), ∀ ε, 0 < ε → ∃ F, ∀ x, |T F x - f x| ≤ ε)
    (hT : ∀ F, Measurable fun a => ∫ x, T F x ∂ν a) (f : C_c(X, ℝ)) :
    Measurable fun a => ∫ x, f x ∂ν a := by
  choose F hF using fun k : ℕ => hdense f (1 / ((k : ℝ) + 1)) (by positivity)
  refine measurable_of_tendsto_metrizable (f := fun k a => ∫ x, T (F k) x ∂ν a) (fun k => hT _)
    (tendsto_pi_nhds.2 fun a => ?_)
  have hbd : ∀ k, |∫ x, T (F k) x ∂ν a - ∫ x, f x ∂ν a| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    rw [← integral_sub (T (F k)).integrable f.integrable]
    have := norm_integral_le_of_norm_le_const (μ := ν a)
      (f := fun x => T (F k) x - f x)
      (Filter.Eventually.of_forall (hF k))
    have hreal := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass a)
    calc |∫ x, (T (F k) x - f x) ∂ν a| = ‖∫ x, (T (F k) x - f x) ∂ν a‖ := (Real.norm_eq_abs _).symm
      _ ≤ 1 / ((k : ℝ) + 1) * (ν a).real univ := this
      _ ≤ 1 / ((k : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = 1 / ((k : ℝ) + 1) := mul_one _
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  exact hbd k

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# The fixed-time fiber kernel

Companion paper, Proposition 2.1.  For fixed times `σ ≤ τ` the fiber measures
`p ↦ comap (↑) (μ (σ, τ, p))` of the terminal measures depend measurably on the source
state, BEFORE any composition or joint-Borel statement.  Measurability is proved from the
integrals against smooth probes: for a probe `F` the integral is the point value
`terminalValue`, which is continuous in `p` (a single classical solution evaluates all of them);
`FixedFiberMeasureGeneral` passes from probes to all measures.

* `measurable_terminalFiberMeasure`: measurable dependence of the fiber measure.
* `terminalFiberKernel`: the kernel `κ σ τ hστ` with `κ σ τ hστ p = comap (↑) (μ q)`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set
open scoped CompactlySupported ENNReal ProbabilityTheory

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
    σ τ hστ :
    Measurable (fun p =>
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
  have hfin := fun p =>
    isFiniteMeasure_terminalFiberRieszMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p
  have hmass := terminalFiberRieszMeasure_univ_le_one n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ
  refine measurable_of_integral_measurable (ν_ σ τ hστ ·) ?_
  refine measurable_integral_of_dense (terminalProbeCcLinear (Ω := Ω) (γ := γ) (τ := τ))
    (ν_ σ τ hστ ·) hmass
    (fun f ε hε => exists_terminalProbe_close hΩo f ε hε) (fun F => ?_)
  have hint : (∫ x, terminalProbeCcLinear F x ∂ν_ σ τ hστ ·) =
      fun p => S σ τ hστ p (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F) := by
    funext p
    rw [integral_terminalFiberRieszMeasure]
    exact (terminalFunctional_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p).2
      (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)
      (terminalProbeCcLinear F) fun x => rfl
  rw [hint]
  have continuous_terminalValue_source :
    Continuous (S σ τ hστ · (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)) := by
    obtain ⟨u, hu, -, -⟩ := hEx τ (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)
    have hfun := by
      funext p
      exact terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)
        u hu
    rw [hfun]
    exact hu.2.1.comp_continuous (KineticPoint.continuous_mk continuous_const
      (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)) (mk_mem_evolutionPastClosedCylinder hστ)
  exact (continuous_terminalValue_source).measurable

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
theorem terminalFiberKernel_apply σ τ hστ p :
    κ σ τ hστ p =
      Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (μ (evolutionQueryOfState Ω γ σ τ hστ p)) :=
  rfl

/-- The fiber kernel has mass at most one. -/
theorem terminalFiberKernel_univ_le_one σ τ hστ p :
    κ σ τ hστ p univ ≤ 1 := by
  rw [terminalFiberKernel_apply, (MeasurableEmbedding.subtype_coe
    (measurableSet_evolutionStateSet_of_isOpen
      (isOpen_of_isAdmissibleEvolutionDomain hΩ))).comap_apply,
    image_univ, Subtype.range_coe]
  exact (measure_mono (subset_univ _)).trans
    (terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      (evolutionQueryOfState Ω γ σ τ hστ p)).1

/-- The fiber kernel is a finite kernel. -/
theorem isFiniteKernel_terminalFiberKernel σ τ hστ :
    ProbabilityTheory.IsFiniteKernel (κ σ τ hστ) :=
  ⟨⟨1, ENNReal.one_lt_top, terminalFiberKernel_univ_le_one n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ⟩⟩

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Translation of the transported coordinate: solutions (translation covariance ingredient)

Companion paper, Proposition 2.1 (domain covariance).  When the coefficient `B` does not depend
on the transported coordinate `z`, the slice-wise operator `∂_σ + B : D_y² + b(y) · ∇_z` commutes
with the shift `z ↦ z + h`.  Consequently the shift of a classical terminal solution is a classical
terminal solution for the shifted datum.

* `kineticVelocityShift`, `terminalDatumShift`: the shifts of points and of terminal data.
* `IsSmoothCompactTerminalDatum.shift`: shifted smooth compact data are smooth compact data.
* `transportedForwardOperator_comp_velocityShift`: the operator commutes with the shift.
* `IsClassicalTerminalSolution.velocityShift`: shifted classical solutions.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set

variable {n : ℕ}

/-- Shift the transported coordinate of a kinetic point by `h`. -/
def kineticVelocityShift (h : PDE.Vec n) (p : KineticPoint n) : KineticPoint n :=
  ⟨p.time, p.position, p.velocity + h⟩

/-- The shift of the transported coordinate of an ambient state, as a homeomorphism. -/
def ambientShiftHomeomorph (h : PDE.Vec n) :
    EvolutionAmbientState n ≃ₜ EvolutionAmbientState n :=
  (Homeomorph.refl (PDE.Vec n)).prodCongr (Homeomorph.addRight h)

/-- The terminal datum `F ∘ (z ↦ z + h)`. -/
def terminalDatumShift (h : PDE.Vec n) (F : BoundedBorel (EvolutionAmbientState n)) :
    BoundedBorel (EvolutionAmbientState n) :=
  F.pullback (evolutionAmbientStateShift h) (HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.measurable_evolutionAmbientStateShift h)

/-- The transported-coordinate shift preserves smooth compactly supported terminal data. -/
theorem IsSmoothCompactTerminalDatum.shift {Ω} {γ} {τ}
    {F} (h : PDE.Vec n)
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

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Translation covariance of the terminal kernel

Companion paper, Proposition 2.1 (domain covariance), translation half.  Assume that `B` does
not depend on the transported coordinate (`hBz`).  Then shifting a smooth terminal solution in
`z` commutes with the evolution, so the terminal point value is shift-invariant, the terminal
measures are intertwined by the ambient shift (by uniqueness of the terminal measures), and so are
the fixed-time fiber kernels.  Everything is proved for the one terminal family `μ` of terminal
measures.

* `terminalValue_shift`: `S σ τ p (F ∘ shift) = S σ τ (shift p) F`.
* `terminalMeasure_shift`: `map shift (μ (σ, τ, p)) = μ (σ, τ, shift p)` (ambient).
* `terminalFiberKernel_translation`: the fiber-kernel form `map shift (κ σ τ p) = κ σ τ (shift p)`.
* `terminalKernel_translation_of_master_eq`: the translation covariance statement for every moving
  fiber kernel `K` whose master measures are the `μ q`; the master kernel `K₀` is such a kernel by
  definition.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set
open scoped ENNReal ProbabilityTheory

section Outside

variable {n : ℕ} {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n} {τ : ℝ}

/-- The preimage of the terminal fiber under the ambient shift is the terminal fiber. -/
theorem preimage_ambientShift_evolutionStateSet h :
    evolutionAmbientStateShift h ⁻¹' evolutionStateSet Ω γ τ = evolutionStateSet Ω γ τ := rfl

/-- Pulling back along the fiber inclusion intertwines the ambient and the fiber shift. -/
theorem comap_map_ambientShift (hU : MeasurableSet (evolutionStateSet Ω γ τ))
    h ν :
    Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n)
        (ν.map (evolutionAmbientStateShift h)) =
      (Measure.comap ((↑) : EvolutionState Ω γ τ → EvolutionAmbientState n) ν).map
        (evolutionStateShift Ω γ τ h) := by
  have he := MeasurableEmbedding.subtype_coe hU
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.measurable_evolutionStateShift Ω γ τ h) hA, he.comap_apply, he.comap_apply,
    Measure.map_apply (HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.measurable_evolutionAmbientStateShift h) (he.measurableSet_image.2 hA)]
  congr 1
  ext x
  constructor
  · aesop
  · rintro ⟨a, ha, rfl⟩
    exact ⟨evolutionStateShift Ω γ τ h a, ha, rfl⟩

end Outside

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

local notation "S" => terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "μ" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

section
variable (hBz : ∀ (σ : ℝ) (y z z' : PDE.Vec n), B σ y z = B σ y z')
include hBz

/-- The terminal point value is invariant under shifting the transported coordinate of both the
source and the datum. -/
theorem terminalValue_shift
    σ τ hστ h p
    F
    hF :
    S σ τ hστ p (terminalDatumShift h F) (hF.shift h) =
      S σ τ hστ (evolutionStateShift Ω γ σ h p) F hF := by
  obtain ⟨u, hu, hu'⟩ := terminalValue_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ
    (evolutionStateShift Ω γ σ h p) F hF
  have velocityShift :
    IsClassicalTerminalSolution Ω γ B b τ (terminalDatumShift h F)
    (fun p => u (kineticVelocityShift h p)) := by
    obtain ⟨⟨C, hC0, hC⟩, hc, hs, hop, ht, hl⟩ := hu
    refine ⟨⟨C, hC0, fun p ↦ hC (kineticVelocityShift h p)⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact hc.comp (KineticPoint.continuous_mk continuous_time continuous_position
          (continuous_velocity.add continuous_const)).continuousOn (fun p hp => hp)
    · exact ContDiffOn.comp
        (g := fun q => u ⟨q.1, q.2.1, q.2.2⟩) hs (contDiff_fst.prodMk
          (contDiff_snd.fst.prodMk (contDiff_snd.snd.add contDiff_const))).contDiffOn (fun q hq => hq)
    · intro p hp
      have transportedForwardOperator_comp_velocityShift :
        transportedForwardOperator B b (fun q => u (kineticVelocityShift h q)) p =
        transportedForwardOperator B b u (kineticVelocityShift h p) := by
        rw [transportedForwardOperator_apply, transportedForwardOperator_apply]
        have e1 : kineticTimeDerivative (fun q => u (kineticVelocityShift h q)) p =
            kineticTimeDerivative u (kineticVelocityShift h p) := rfl
        have e2 : diffusedHessian (fun q => u (kineticVelocityShift h q)) p =
            diffusedHessian u (kineticVelocityShift h p) := rfl
        have e3 : kineticVelocityGradient (fun q => u (kineticVelocityShift h q)) p =
            kineticVelocityGradient u (kineticVelocityShift h p) := by
          funext i
          simp [kineticVelocityGradient]
          have := fderiv_comp_add_right (𝕜 := ℝ) (f := fun v => u ⟨p.time, p.position, v⟩)
            (x := p.velocity) h
          congr 1
        have e4 : fullKineticCoefficientAt B p = fullKineticCoefficientAt B (kineticVelocityShift h p) :=
          hBz _ _ _ _
        rw [e1, e2, e3, e4]
        rfl
      rw [transportedForwardOperator_comp_velocityShift]
      exact hop (kineticVelocityShift h p) hp
    · intro p hp
      exact ht (kineticVelocityShift h p) hp
    · intro p hp
      exact hl (kineticVelocityShift h p) hp
  rw [terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p _
    (hF.shift h) _ velocityShift, ← hu']
  rfl

/-- The ambient push-forward of the terminal measure along the shift of the transported coordinate
is the terminal measure of the shifted source. -/
theorem terminalMeasure_shift
    σ τ hστ h p :
    (μ (evolutionQueryOfState Ω γ σ τ hστ p)).map (evolutionAmbientStateShift h) =
      μ (evolutionQueryOfState Ω γ σ τ hστ (evolutionStateShift Ω γ σ h p)) := by
  have hspec := terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    (evolutionQueryOfState Ω γ σ τ hστ p)
  have hsh := SectionTwo.measurable_evolutionAmbientStateShift h
  refine terminalMeasure_eq_of_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    (evolutionQueryOfState Ω γ σ τ hστ (evolutionStateShift Ω γ σ h p)) _ ?_ ?_ ?_
  · rw [Measure.map_apply hsh MeasurableSet.univ, preimage_univ]
    exact hspec.1
  · show ((μ (evolutionQueryOfState Ω γ σ τ hστ p)).map (evolutionAmbientStateShift h)).restrict
        (evolutionStateSet Ω γ τ) = _
    rw [Measure.restrict_map hsh (measurableSet_evolutionStateSet_of_isOpen
      (isOpen_of_isAdmissibleEvolutionDomain hΩ)), preimage_ambientShift_evolutionStateSet]
    exact congrArg (·.map (evolutionAmbientStateShift h)) hspec.2.1
  · intro F hF
    rw [integral_map hsh.aemeasurable F.measurable.aestronglyMeasurable]
    exact (hspec.2.2 (terminalDatumShift h F) (hF.shift h)).trans
      (terminalValue_shift n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx hBz
        σ τ hστ h p F hF)

/-- Translation covariance at the level of the fixed-time fiber kernel `κ`: the pushforward of `κ σ
τ p` under the transported-coordinate shift is `κ σ τ` of the shifted source. -/
theorem terminalFiberKernel_translation
    σ τ hστ h p :
    Measure.map (evolutionStateShift Ω γ τ h) (κ σ τ hστ p) =
      κ σ τ hστ (evolutionStateShift Ω γ σ h p) := by
  rw [terminalFiberKernel_apply, terminalFiberKernel_apply,
    ← terminalMeasure_shift n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx hBz σ τ hστ h p,
    comap_map_ambientShift (measurableSet_evolutionStateSet_of_isOpen
      (isOpen_of_isAdmissibleEvolutionDomain hΩ))]

end

/-- Translation covariance for every moving fiber kernel `K` whose master measures are the
terminal measures `μ q`; the master kernel `K₀` is such a kernel by definition. -/
theorem terminalKernel_translation_of_master_eq
    (K : MovingFiberKernel Ω γ) (hK : ∀ q, K.master q = μ q)
    (hBz : ∀ σ y z z', B σ y z = B σ y z')
    σ τ hστ h p :
    Measure.map (evolutionStateShift Ω γ τ h)
      (K.fiberKernel (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ p) =
    K.fiberKernel (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
      σ τ hστ (evolutionStateShift Ω γ σ h p) := by
  rw [MovingFiberKernel.fiberKernel_apply, MovingFiberKernel.fiberKernel_apply, hK, hK]
  exact terminalFiberKernel_translation n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx hBz σ τ hστ h p

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# The integral operators of the terminal evolution

Companion paper, Proposition 2.1 and the endpoint, positivity and contraction clauses of
Proposition 2.1: the bounded Borel operator `P₀ σ τ hστ f p = ∫ f d(κ σ τ hστ p)` and its
basic properties, all for the SAME fiber kernel `κ` built from the terminal measures.

* `exists_unique_terminalIntegralOperator`: the integral operators exist and are unique.
* `terminalOperators`: the full family, chosen from the `∃!` statements; `terminalOperators_apply`.
* `terminalOperators_basic`: endpoint identity, positivity, `P₀ 1 ≤ 1`, `κ σ σ = id`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set
open scoped CompactlySupported ENNReal ProbabilityTheory

section Outside

variable {Y : Type*} [MeasurableSpace Y] (f : BoundedBorel Y) (μ : Measure Y)

/-- Bounded Borel functions are integrable for finite measures. -/
theorem integrable_boundedBorel [IsFiniteMeasure μ] : Integrable (fun y => f y) μ := by
  obtain ⟨C, -, hC⟩ := f.exists_bound
  exact Integrable.of_bound f.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

/-- The integral of a bounded Borel function against a subprobability measure is bounded by
the bound of the function. -/
theorem abs_integral_boundedBorel_le (hμ : μ univ ≤ 1) {C} (hC0 : 0 ≤ C) (hC : ∀ y, |f y| ≤ C) :
    |∫ y, f y ∂μ| ≤ C := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have hreal := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ)
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => f y)
    (Filter.Eventually.of_forall hC)
  calc |∫ y, f y ∂μ| = ‖∫ y, f y ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ C * μ.real univ := this
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hreal hC0
    _ = C := mul_one C

end Outside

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

section
variable (σ τ : ℝ)

/-- The integral of a bounded Borel function against the fiber kernel, as a bounded Borel
function of the source state. -/
def terminalIntegralDatum (hστ : σ ≤ τ) (f : BoundedBorel (EvolutionState Ω γ τ)) :
    BoundedBorel (EvolutionState Ω γ σ) :=
  haveI := isFiniteKernel_terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ
  ⟨fun p => ∫ x, f x ∂(κ σ τ hστ p),
    (MeasureTheory.StronglyMeasurable.integral_kernel f.measurable.stronglyMeasurable :
      StronglyMeasurable fun p => ∫ x, f x ∂(κ σ τ hστ p)).measurable, by
    obtain ⟨C, hC0, hC⟩ := f.exists_bound
    exact ⟨C, hC0, fun p => abs_integral_boundedBorel_le f _
      (terminalFiberKernel_univ_le_one n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p) hC0 hC⟩⟩

/-- The integral operator against the fiber kernel is the unique real-linear map of
bounded Borel functions with the integral formula. -/
theorem exists_unique_terminalIntegralOperator hστ :
    ∃! T : BoundedBorel (EvolutionState Ω γ τ) →ₗ[ℝ] BoundedBorel (EvolutionState Ω γ σ),
      ∀ f p,
        T f p = ∫ x, f x ∂(κ σ τ hστ p) := by
  have hfin := isFiniteKernel_terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ
  let T : BoundedBorel (EvolutionState Ω γ τ) →ₗ[ℝ] BoundedBorel (EvolutionState Ω γ σ) :=
    { toFun := terminalIntegralDatum n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ
      map_add' := fun f g => BoundedBorel.ext fun p => integral_add (integrable_boundedBorel f _) (integrable_boundedBorel g _)
      map_smul' := fun c f => BoundedBorel.ext fun p => integral_const_mul c _ }
  refine ⟨T, fun f p => rfl, fun T' hT' => ?_⟩
  exact LinearMap.ext fun f => BoundedBorel.ext fun p => by
    rw [hT']; rfl

end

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
    σ τ hστ
    f p :
    P₀ σ τ hστ f p = ∫ x, f x ∂(κ σ τ hστ p) :=
  (exists_unique_terminalIntegralOperator n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ).choose_spec.1
    f p

/-- At equal times the fiber kernel is the identity kernel (Dirac characterization of the terminal
measure). -/
theorem terminalFiberKernel_self σ :
    κ σ σ le_rfl = ProbabilityTheory.Kernel.id := by
  refine ProbabilityTheory.Kernel.ext fun p => ?_
  rw [terminalFiberKernel_apply, ProbabilityTheory.Kernel.id_apply, terminalMeasure_eq_dirac]
  have hemb := MeasurableEmbedding.subtype_coe
    (measurableSet_evolutionStateSet_of_isOpen (γ := γ) (τ := σ)
      (isOpen_of_isAdmissibleEvolutionDomain hΩ))
  refine Measure.ext fun A hA => ?_
  rw [hemb.comap_apply, Measure.dirac_apply' _ (hemb.measurableSet_image.2 hA),
    Measure.dirac_apply' _ hA]
  by_cases h : p ∈ A
  · simp [h]
  · simp [h]

/-- Endpoint identity, positivity, subprobability contraction, and the identity kernel at
equal times, all for the same `μ`-derived `κ` and `P₀`. -/
theorem terminalOperators_basic :
    (∀ σ, P₀ σ σ le_rfl =
      LinearMap.id) ∧
    (∀ σ τ hστ f,
      0 ≤ f → 0 ≤ P₀ σ τ hστ f) ∧
    (∀ σ τ hστ, P₀ σ τ hστ 1 ≤
      1) ∧
    (∀ σ, κ σ σ le_rfl =
      ProbabilityTheory.Kernel.id) := by
  refine ⟨fun σ => ?_, fun σ τ hστ f hf p => ?_, fun σ τ hστ p => ?_, fun σ => ?_⟩
  · refine LinearMap.ext fun f => BoundedBorel.ext fun p => ?_
    rw [terminalOperators_apply,
      terminalFiberKernel_self,
      ProbabilityTheory.Kernel.id_apply, integral_dirac' _ _ f.measurable.stronglyMeasurable]
    rfl
  · rw [BoundedBorel.zero_apply, terminalOperators_apply]
    exact integral_nonneg hf
  · rw [terminalOperators_apply]
    simp
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using
      (terminalFiberKernel_univ_le_one n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p))
  · exact terminalFiberKernel_self n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Classical representation of the terminal integral operators

The same classical solution chosen from `hEx` represents all earlier point evaluations.
This is the shared-witness clause of the shared witness, independent of kernel composition.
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

local notation "μ" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The integral operator agrees with the characterized smooth terminal point value. -/
theorem terminalOperators_apply_smooth
    σ τ hστ p
    F
    hF :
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
  apply (congrArg (∫ x, terminalStateDatum F x ∂·) hc).trans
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
    τ F
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ u,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      (∀ σ hστ p,
        u ⟨σ, p.1.1, p.1.2⟩ = P₀ σ τ hστ (terminalStateDatum F) p) ∧
      (∀ v,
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

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set Function

/-!
# Smooth compact interior cutoffs

Cutoffs equal one on a prescribed compact subset of an open finite-dimensional state
space. Their entire topological support remains in the open set.
-/

/-- A continuous bounded function vanishing outside an open set can be cut off with
arbitrarily small error relative to any continuous positive proper weight. -/
theorem exists_smooth_cutoff_weighted_error
    {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U} (hU : IsOpen U) g W (hg : Continuous g)
    (hW : Continuous W) (hW1 : ∀ x, 1 ≤ W x)
    (hproper : ∀ R, IsCompact {x | W x ≤ R})
    (hzero : ∀ x ∉ U, g x = 0) {C ε} (hC : ∀ x, |g x| ≤ C) (hε : 0 < ε) :
    ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, |g x - χ x * g x| ≤ ε * W x) := by
  let K := {x | ε * W x ≤ |g x|}
  have hKU : K ⊆ U := by
    intro x hx
    by_contra hxu
    exact (not_le_of_gt (mul_pos hε (lt_of_lt_of_le zero_lt_one (hW1 x)))) (by
      grind)
  obtain ⟨χ, hχ, hc, hs, hr, hone⟩ := HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.exists_smooth_cutoff
    ((hproper (C / ε)).of_isClosed_subset
      (isClosed_le (continuous_const.mul hW) hg.abs)
      (fun x hx => (le_div_iff₀ hε).mpr (by
        simpa [mul_comm] using (show ε * W x ≤ |g x| from hx).trans (hC x)))) hU hKU
  refine ⟨χ, hχ, hc, hs, hr, fun x => ?_⟩
  by_cases hx : x ∈ K
  · rw [hone x hx, one_mul, sub_self, abs_zero]
    exact mul_nonneg hε.le (zero_le_one.trans (hW1 x))
  · calc
      |g x - χ x * g x| = |(1 - χ x) * g x| := by congr 1; ring
      _ = (1 - χ x) * |g x| := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hr x).2)]
      _ ≤ 1 * |g x| := mul_le_mul_of_nonneg_right
        (by linarith only [(hr x).1]) (abs_nonneg _)
      _ ≤ ε * W x := by simpa using (not_le.mp hx).le

/-! # Increasing smooth compact cutoffs of an open finite-dimensional set -/

section
variable {E : Type*}

/-- Accumulate cutoffs using the smooth union operation `a + (1-a)b`. -/
def accumulatedCutoffs (χ : ℕ → E → ℝ) : ℕ → E → ℝ
  | 0 => χ 0
  | j + 1 => fun x => accumulatedCutoffs χ j x + (1 - accumulatedCutoffs χ j x) * χ (j + 1) x

section
variable (χ : ℕ → E → ℝ) (hχ : ∀ j x, 0 ≤ χ j x ∧ χ j x ≤ 1)
include hχ

/-- Accumulated cutoffs take values in `[0,1]` when all their inputs do. -/
theorem accumulatedCutoffs_bounds :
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
    dsimp [accumulatedCutoffs]
    constructor <;> nlinarith only [ha.1, hprod, hnon]

/-- Accumulated cutoffs increase pointwise. -/
theorem monotone_accumulatedCutoffs (x : E) :
    Monotone (fun j => accumulatedCutoffs χ j x) := by
  apply monotone_nat_of_le_succ
  intro j
  exact le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr (accumulatedCutoffs_bounds χ hχ j x).2) (hχ (j + 1) x).1)

end

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every open finite-dimensional real set has increasing smooth compact interior cutoffs,
eventually identically one at each of its points. -/
theorem exists_increasing_smooth_interior_cutoffs [FiniteDimensional ℝ E]
    {U} (hU : IsOpen U) :
    ∃ χ : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (χ j) ∧ HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ U) ∧
      (∀ j x, 0 ≤ χ j x ∧ χ j x ≤ 1) ∧ (∀ x, Monotone (fun j => χ j x)) ∧
      ∀ x ∈ U, ∃ N, ∀ j, N ≤ j → χ j x = 1 := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have : SigmaCompactSpace U := inferInstance
  let K j := Subtype.val '' compactCovering U j
  have hK j :=
    (isCompact_compactCovering U j).image continuous_subtype_val
  have hKU j : K j ⊆ U := fun x hx => by
    grind
  choose χ hs hc ht hb h1 using
    fun j => HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.exists_smooth_cutoff (hK j) hU (hKU j)
  refine ⟨accumulatedCutoffs χ, by
      have hχ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (χ j) ∧ HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ U := fun j => ⟨hs j, hc j, ht j⟩
      intro j
      induction j with
      | zero => exact hχ 0
      | succ j ih =>
        refine ⟨ih.1.add ((contDiff_const.sub ih.1).mul (hχ (j + 1)).1),
          ih.2.1.add (hχ (j + 1)).2.1.mul_left, ?_⟩
        exact (tsupport_add _ _).trans (union_subset ih.2.2
          (tsupport_mul_subset_right.trans (hχ (j + 1)).2.2)), accumulatedCutoffs_bounds χ hb,
    monotone_accumulatedCutoffs χ hb, ?_⟩
  intro x hx
  obtain ⟨N, hN⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
  have hχN := h1 N x ⟨⟨x, hx⟩, hN, rfl⟩
  refine ⟨N, fun j hj => le_antisymm (accumulatedCutoffs_bounds χ hb j x).2 ?_⟩
  calc
    1 = χ N x := hχN.symm
    _ ≤ accumulatedCutoffs χ N x := by
        cases N with
        | zero => exact le_rfl
        | succ N =>
          have hp := mul_nonneg (accumulatedCutoffs_bounds χ hb N x).1 (sub_nonneg.mpr (hb (N + 1) x).2)
          dsimp [accumulatedCutoffs]
          nlinarith only [hp]
    _ ≤ accumulatedCutoffs χ j x := monotone_accumulatedCutoffs χ hb x hj

end

end

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped Topology

/-!
# Intermediate slices of a classical terminal solution

Zero extension across the lateral boundary is continuous. Strictly earlier slices
are smooth on the open state fiber. These facts justify compact interior cutoff data.
-/

section
variable {n : ℕ} {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n} {B : FullKineticCoefficient n}
  {b : PDE.Vec n → PDE.Vec n} {τ r : ℝ} {F : BoundedBorel (EvolutionAmbientState n)}
  {u : KineticPoint n → ℝ} (hu : IsClassicalTerminalSolution Ω γ B b τ F u)
include hu

section
variable (hrτ : r ≤ τ)
include hrτ

/-- Extending an intermediate slice by zero outside its state fiber is continuous. -/
theorem IsClassicalTerminalSolution.continuous_zeroExtended_slice :
    Continuous ((evolutionStateSet Ω γ r).indicator
      (fun x : EvolutionAmbientState n => u ⟨r, x.1, x.2⟩)) := by
  apply continuous_indicator ?_ (by
      refine hu.2.1.comp
        (KineticPoint.continuous_mk continuous_const continuous_fst continuous_snd).continuousOn ?_
      intro x hx
      have hx' : x ∈ closure (movingDomain Ω γ r) ×ˢ univ := by
        simpa [evolutionStateSet, closure_prod_eq, closure_univ] using hx
      exact ⟨hrτ, hx'.1⟩)
  intro x hx
  have hx' : x ∈ frontier (movingDomain Ω γ r) ×ˢ univ := by
    simpa [evolutionStateSet] using hx
  exact hu.2.2.2.2.2 ⟨r, x.1, x.2⟩ ⟨hrτ, hx'.1⟩

end

/-- A strictly earlier slice is smooth on the open state fiber. -/
theorem IsClassicalTerminalSolution.contDiffOn_slice (hrτ : r < τ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EvolutionAmbientState n => u ⟨r, x.1, x.2⟩)
      (evolutionStateSet Ω γ r) := hu.2.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x hx => ⟨hrτ, hx.1⟩)

end

open Metric

/-! # Proper state weights and Euclidean radial control

The ambient norm is used only for compactness. The propagated comparison error is
expressed in the source's explicit Euclidean squared radius.
-/

/-- Sublevel sets of the quadratic norm weight are compact in finite dimension. -/
theorem isCompact_quadratic_weight_sublevel
    {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    R : IsCompact {x : E | 1 + ‖x‖ ^ 2 ≤ R} := by
  apply (isCompact_closedBall (0 : E) (|R| + 1)).of_isClosed_subset
    (isClosed_le (continuous_const.add (continuous_norm.pow 2)) continuous_const)
  intro x hx
  rw [mem_closedBall_zero_iff]
  have hx' : 1 + ‖x‖ ^ 2 ≤ R := hx
  nlinarith only [norm_nonneg x, le_abs_self R, sq_nonneg (‖x‖ - 1), (abs_nonneg R), hx']

/-- The quadratic ambient norm weight is bounded by the actual Euclidean state weight. -/
theorem quadratic_state_weight_le_radial {n} r (x : EvolutionAmbientState n) :
    1 + ‖x‖ ^ 2 ≤ 1 + radialSq ⟨r, x.1, x.2⟩ := by
  have hcomponent (y : PDE.Vec n) : ‖y‖ ^ 2 ≤ PDE.vecNormSq y := by
    rw [← PDE.vecEuclideanNorm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (PDE.vecEuclideanNorm_nonneg _)).mpr
      (PDE.norm_le_vecEuclideanNorm y)
  rw [Prod.norm_def]
  dsimp [radialSq]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]
    linarith only [hcomponent x.2, PDE.vecNormSq_nonneg x.1]
  · rw [max_eq_left h]
    linarith only [hcomponent x.1, PDE.vecNormSq_nonneg x.2]

/-!
# Compact approximation of a genuine intermediate trace

Only the compact cutoff data are eligible inputs to classical terminal existence.
The trace itself is never passed to `hEx`.
-/

/-- A strictly earlier classical slice has smooth compact interior approximants with
an arbitrarily small Euclidean weighted error and the same uniform bound. -/
theorem IsClassicalTerminalSolution.exists_compact_slice_approximation
    {n} {Ω} (hΩ : IsOpen Ω) {γ}
    {B} {b}
    {τ r C ε} {F} {u}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) (hrτ : r < τ)
    (hC0 : 0 ≤ C) (hC : ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ C)
    (hε : 0 < ε) :
    ∃ G : BoundedBorel (EvolutionAmbientState n),
      IsSmoothCompactTerminalDatum Ω γ r G ∧ (∀ x, |G x| ≤ C) ∧
      ∀ p ∈ evolutionTerminalClosure Ω γ r,
        |u p - G (p.position, p.velocity)| ≤ ε * (1 + radialSq p) := by
  let U := evolutionStateSet Ω γ r
  let f : EvolutionAmbientState n → ℝ := fun x => u ⟨r, x.1, x.2⟩
  let g := U.indicator f
  have hU : IsOpen U := (isOpen_movingDomain hΩ r).prod isOpen_univ
  have hgb : ∀ x, |g x| ≤ C := by
    intro x
    dsimp [g]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact hC ⟨r, x.1, x.2⟩ ⟨hrτ.le, subset_closure hx.1⟩
    · rw [indicator_of_notMem hx, abs_zero]
      exact hC0
  obtain ⟨χ, hχ, hc, hs, hr, herr⟩ := exists_smooth_cutoff_weighted_error hU g
    (1 + ‖·‖ ^ 2) (hu.continuous_zeroExtended_slice hrτ.le) (continuous_const.add (continuous_norm.pow 2))
    (fun x => le_add_of_nonneg_right (sq_nonneg _))
    isCompact_quadratic_weight_sublevel (fun x hx => indicator_of_notMem hx f) hgb hε
  have heq : (fun x => χ x * g x) = (fun x => χ x * f x) := by
    funext x
    dsimp [g]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
    · rw [notMem_support.mp
        (fun hxχ => hx (hs (subset_closure hxχ))), zero_mul, zero_mul]
  have hprod :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => χ x * (fun x => u { time := r, position := x.1, velocity := x.2 }) x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact hχ.contDiffAt.mul ((hu.contDiffOn_slice hrτ).contDiffAt (hU.mem_nhds (hs hx)))
    · have hz : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ => (0 : ℝ)) x := contDiffAt_const
      apply hz.congr_of_eventuallyEq
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hx)] with y hy
      simp [hy]
  rw [← heq] at hprod
  have hbound : ∀ x, |χ x * g x| ≤ C := by
    intro x
    rw [abs_mul, abs_of_nonneg (hr x).1]
    exact (mul_le_mul_of_nonneg_right (hr x).2 (abs_nonneg _)).trans
      (by simpa using hgb x)
  refine ⟨⟨fun x => χ x * g x, hprod.continuous.measurable, ⟨C, hC0, hbound⟩⟩, ⟨hprod, hc.mul_right, tsupport_mul_subset_left.trans hs⟩, hbound, ?_⟩
  intro p hp
  have hgp : g (p.position, p.velocity) = u p := by
    dsimp only [g]
    by_cases hx : (p.position, p.velocity) ∈ U
    · rw [indicator_of_mem hx]
      change u ⟨r, p.position, p.velocity⟩ = u p
      congr 1
      exact KineticPoint.ext hp.1.symm rfl rfl
    · rw [indicator_of_notMem hx]
      refine (hu.2.2.2.2.2 p ⟨hp.1.trans_le hrτ.le, hp.1 ▸ ?_⟩).symm
      rw [(isOpen_movingDomain hΩ r).frontier_eq]
      exact ⟨hp.2, fun hy => hx ⟨hy, mem_univ _⟩⟩
  have hh := herr (p.position, p.velocity)
  rw [hgp] at hh
  have hw := quadratic_state_weight_le_radial r (p.position, p.velocity)
  have hpident : ⟨r, p.position, p.velocity⟩ = p :=
    KineticPoint.ext hp.1.symm rfl rfl
  rw [hpident] at hw
  change |u p - χ (p.position, p.velocity) * g (p.position, p.velocity)| ≤ _
  rw [hgp]
  exact hh.trans (mul_le_mul_of_nonneg_left hw hε.le)

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Composition on smooth compact terminal data

Compact intermediate approximants have uniformly bounded data. Weighted comparison
identifies their solution values with the original solution; dominated convergence
identifies their integrals with the integral of the original intermediate trace.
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

local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

local notation "P₀" => terminalOperators n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The terminal integral operators compose on smooth compact terminal data. -/
theorem terminalOperators_comp_smooth
    (σ r τ : ℝ) hσr (hrτ : r ≤ τ)
    F
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    P₀ σ τ (hσr.trans hrτ) (terminalStateDatum F) =
      P₀ σ r hσr (P₀ r τ hrτ (terminalStateDatum F)) := by
  have hself t := (terminalOperators_basic n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx).1 t
  by_cases heq : r = τ
  · subst τ
    rw [hself]
    rfl
  obtain ⟨C, hC0, hCF⟩ := F.exists_bound
  obtain ⟨u, hu, hCu, _⟩ := hEx τ F hF
  have hrep (s : ℝ) (hst : s ≤ τ) (p : EvolutionState Ω γ s) :
      P₀ s τ hst (terminalStateDatum F) p = u ⟨s, p.1.1, p.1.2⟩ := by
    rw [terminalOperators_apply_smooth]
    exact terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
      s τ hst p F hF u hu
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε j : 0 < ε j := by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex j := hu.exists_compact_slice_approximation
    (isOpen_of_isAdmissibleEvolutionDomain hΩ) (lt_of_le_of_ne hrτ heq) hC0 (hCu C hC0 hCF) (hε j)
  choose G hG hGC hGerr using hex
  have hvex j := hEx r (G j) (hG j)
  choose v hv hvbound hvuniq using hvex
  have herr j p hp := by
    apply classical_intermediate_abs_sub_le_growth
      (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 hlam hB_ell hb_lipschitz
      hrτ (hε j).le hu (hv j) ?_ p hp
    intro q hq
    rw [(hv j).2.2.2.2.1 q hq]
    exact hGerr j q hq
  apply BoundedBorel.ext
  intro p
  have hpoint (x : EvolutionState Ω γ r) :
      Tendsto (G · x.1) atTop (𝓝 (u ⟨r, x.1.1, x.1.2⟩)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp [Real.norm_eq_abs, abs_sub_comm]
    apply squeeze_zero (fun j => abs_nonneg _)
      (hGerr · ⟨r, x.1.1, x.1.2⟩ ⟨rfl, subset_closure x.2.1⟩)
    simpa using hεlim.mul_const
      (1 + radialSq ⟨r, x.1.1, x.1.2⟩)
  have := isFiniteKernel_terminalFiberKernel n hn lam Lam m L_b
    hlam hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell
    hb_smooth hb_lipschitz hb_coercive hEx σ r hσr
  have hint := tendsto_integral_of_dominated_convergence (μ := κ σ r hσr p)
    (fun _ => C)
    (fun j => ((G j).measurable.comp measurable_subtype_coe).aestronglyMeasurable)
    (integrable_const C)
    (fun j => Eventually.of_forall fun x => hGC j x.1)
    (Eventually.of_forall hpoint)
  have hlim : Tendsto (v · ⟨σ, p.1.1, p.1.2⟩) atTop
      (𝓝 (∫ x : EvolutionState Ω γ r, u ⟨r, x.1.1, x.1.2⟩ ∂κ σ r hσr p)) := by
    have heval (j : ℕ) : v j ⟨σ, p.1.1, p.1.2⟩ =
        ∫ x : EvolutionState Ω γ r, G j x.1 ∂κ σ r hσr p := by
      rw [← terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
        σ r hσr p (G j) (hG j) (v j) (hv j), ← terminalOperators_apply_smooth,
        terminalOperators_apply]
      rfl
    simpa [heval] using hint
  rw [hrep, terminalOperators_apply]
  have heq := tendsto_nhds_unique (by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp [Real.norm_eq_abs, abs_sub_comm]
    apply squeeze_zero (fun j => abs_nonneg _) (fun j => herr j _
      (mk_mem_evolutionPastClosedCylinder hσr p))
    simpa using hεlim.mul_const
      (growthBarrier (growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) L_b)
        r ⟨σ, p.1.1, p.1.2⟩)) hlim
  exact heq.trans (integral_congr_ae (Eventually.of_forall fun x => (hrep r hrτ x).symm))

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov
