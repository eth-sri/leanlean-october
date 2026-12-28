module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Maximum.ComparisonBoundaryLimit
public import HypoellipticAleksandrov.Green.BorelKineticBoundaryNonempty
public import HypoellipticAleksandrov.Evolution.GaussianProfilePositionDeriv
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import HypoellipticAleksandrov.Holder.NearFull
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import HypoellipticAleksandrov.Holder.ExistsParabolicCutoff
public import HypoellipticAleksandrov.Occupation.GreenPhase
public import HypoellipticAleksandrov.Green.AeEnormLeOfSetIntegralEnormLe
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import HypoellipticAleksandrov.Decay.ComparisonClosureForwardCylinderEq
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Constructions.SumProd
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import HypoellipticAleksandrov.Holder.IsSmoothNearSlices

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology MatrixOrder Matrix.Norms.Elementwise Convolution BigOperators ContDiff

namespace KineticAleksandrovChallenge

/-- Replace only matrices violating the source ellipticity bounds. -/
def borelEllipticRepresentative {d : ℕ} (lam Lam : ℝ) (A : CoefficientField d) :
    CoefficientField d := by
  classical
  exact fun t v => if lam • 1 ≤ A t v ∧ A t v ≤ Lam • 1
  then A t v else lam • 1

attribute [local instance] borelMatrixContinuousENorm in
/-- Global ellipticity provides the local integrability required for convolution. -/
theorem borel_coefficient_locallyIntegrable {d : ℕ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : CoefficientField d)
    (hBorel : IsBorelCoefficient A)
    (hlo : HasLowerEllipticity lam A) (hhi : HasUpperEllipticity Lam A) :
    LocallyIntegrable (coefficientAt A) volume := by
  let : ContinuousENorm (Mat d) :=
    inferInstanceAs (ContinuousENorm (Fin d → Fin d → ℝ))
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  change Measurable (coefficientAt A) at hBorel
  have hLam0 := (hlam.le.trans hLam)
  apply (locallyIntegrable_const Lam).mono hBorel.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg hLam0,Matrix.norm_le_iff hLam0]
  intro i j
  exact abs_apply_le_of_loewner hlam (hlo z.1 z.2) (hhi z.1 z.2) i j

attribute [local instance] borelMatrixContinuousENorm in
/-- Normalised convolution acts only in the time and velocity variables. -/
def borelSmoothCoefficient {d : ℕ} (φ : ContDiffBump (0 : ℝ × Vec d))
    (A : CoefficientField d) : CoefficientField d := fun t v =>
  (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] coefficientAt A) (t,v)

attribute [local instance] borelMatrixContinuousENorm in
/-- The shrinking bumps have a fixed ratio of outer and inner radii. -/
def borelCoefficientBump (d j : ℕ) : ContDiffBump (0 : ℝ × Vec d) :=
  ⟨(1 / (j + 1)) / 2,1 / (j + 1),by positivity,
    half_lt_self (by positivity)⟩

/-- The Lp triangle inequality with finite real-valued norms. -/
theorem borel_real_norm_add_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {p : ℝ} (hp : 1 ≤ p) {f g : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    (eLpNorm (f + g) (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm f (ENNReal.ofReal p) μ).toReal +
      (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
  simpa [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] using ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp) )

/-- Bounded nonnegative errors converging a.e. vanish in every finite real Lp norm. -/
theorem borel_bounded_error_norm_tendsto {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {p B : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (e : ℕ → E → ℝ) (hm : ∀ j, AEStronglyMeasurable (e j) μ)
    (hnn : ∀ j, ∀ᵐ z ∂μ, 0 ≤ e j z)
    (hb : ∀ j, ∀ᵐ z ∂μ, e j z ≤ B)
    (hc : ∀ᵐ z ∂μ, Tendsto (fun j => e j z) atTop (𝓝 0)) :
    Tendsto (fun j => (eLpNorm (e j) (ENNReal.ofReal p) μ).toReal) atTop (𝓝 0) := by
  have hmem j : MemLp (e j) (ENNReal.ofReal p) μ := by
    apply (memLp_const B).of_le (hm j)
    filter_upwards [hnn j,hb j] with z hz hzB
    simpa [Real.norm_of_nonneg hz,Real.norm_of_nonneg hB] using hzB
  have hpower j :=
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable (hm j)
  have hbound j : ∀ᵐ z ∂μ, ‖e j z ^ p‖ ≤ B ^ p := by
    filter_upwards [hnn j,hb j] with z hz hzB
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hz _)]
    gcongr
  have hconv : ∀ᵐ z ∂μ, Tendsto (fun j => e j z ^ p) atTop (𝓝 0) := by
    filter_upwards [hc] with z hz
    simpa [Function.comp_def,Real.zero_rpow hp.ne'] using
      (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hz
  have hi := tendsto_integral_of_dominated_convergence (fun _ => B ^ p)
    hpower (integrable_const _) hbound hconv
  simp at hi
  have ht := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).tendsto 0).comp hi
  simp only [Function.comp_def,Real.zero_rpow (by positivity : 1 / p ≠ 0)] at ht
  convert ht using 1
  funext j
  exact abp_eLpNorm_toReal_nonneg hp (hmem j) (hnn j)

/-- Tonelli lifts every a.e. time--velocity assertion, with no position dependence. -/
theorem borel_timeVelocity_ae_lift {d : ℕ} {p : (ℝ × Vec d) → Prop}
    (hp : ∀ᵐ z ∂(volume : Measure (ℝ × Vec d)), p z) :
    ∀ᵐ P ∂(volume : Measure (KineticPoint d)), p (P.time,P.velocity) := by
  have hproj : Measure.QuasiMeasurePreserving
      (Prod.fst : (ℝ × Vec d) × Vec d → ℝ × Vec d) volume volume :=
    Measure.quasiMeasurePreserving_fst
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × Vec d) × Vec d ≃ᵐ
        ℝ × (Vec d × Vec d)) volume volume := volume_preserving_prodAssoc
  have hswap : MeasurePreserving
      (fun z : ℝ × (Vec d × Vec d) => (z.1,z.2.2,z.2.1)) volume volume :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  have hback := MeasurePreserving.symm MeasurableEquiv.prodAssoc hassoc
  have hp' := (hproj.comp (hback.comp hswap).quasiMeasurePreserving).ae hp
  exact (KineticPoint.measurePreserving_equivProd d).quasiMeasurePreserving.ae hp'

/-- Localizing a nonnegative source to the positive set does not increase its real Lp norm. -/
theorem localized_positive_source_norm_le {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] (μ : Measure α) {Q : Set α} (hQ : IsOpen Q)
    (u f : α → ℝ) (hu : ContinuousOn u Q) (p : ℝ≥0∞)
    (hLp : MemLp (fun x => max (f x) 0) p (μ.restrict Q)) :
    (eLpNorm ({x | 0 < u x}.indicator (fun x => max (f x) 0)) p (μ.restrict Q)).toReal ≤
      (eLpNorm (fun x => max (f x) 0) p (μ.restrict Q)).toReal := by
  classical
  have hs : MeasurableSet (Q ∩ {x | 0 < u x}) :=
    (hu.isOpen_inter_preimage hQ isOpen_Ioi).measurableSet
  have heq : (Q ∩ {x | 0 < u x}).indicator (fun x => max (f x) 0)
      =ᵐ[μ.restrict Q] {x | 0 < u x}.indicator (fun x => max (f x) 0) := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
    simp only [indicator, mem_inter_iff, hx, true_and]
  rw [← eLpNorm_congr_ae heq]
  exact ENNReal.toReal_mono hLp.eLpNorm_ne_top
    (eLpNorm_indicator_le _ hs)

/-- Green measure chosen only from the proved existence and uniqueness theorem. -/
def greenMeasure {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞) (hS : 0 < S)
    (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ] :
    Measure (ElapsedTime S × EvolutionAmbientState d) :=
  (existsUnique_greenMeasure K σ₀ S μ).exists.choose

/-- The defining Green action accompanies the unique-choice measure. -/
theorem greenMeasure_spec {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞) (hS : 0 < S)
    (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ] :
    IsGreenMeasure K σ₀ S μ (greenMeasure K σ₀ S hS μ) :=
  (existsUnique_greenMeasure K σ₀ S μ).exists.choose_spec

/-- Source coefficient reflection preserves pointwise symmetry. -/
theorem isSymmetricCoefficient_kineticReflectedCoefficient {d : ℕ}
    (A : CoefficientField d) (hA : IsSymmetricCoefficient A) :
    IsSymmetricCoefficient (kineticReflectedCoefficient A) := fun s v => hA (-s) v

/-- Source time reflection preserves the existing C-infinity coefficient class. -/
theorem isSmoothCoefficient_kineticReflectedCoefficient {d : ℕ} (A : CoefficientField d)
    (hA : IsSmoothCoefficient A) :
    IsSmoothCoefficient (kineticReflectedCoefficient A) :=
  hA.comp (contDiff_fst.neg.prodMk contDiff_snd)

/-- Smoothness and the exact range and threshold properties of the cutoff. -/
theorem abpPositiveCutoff_spec {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (abpPositiveCutoff ε) ∧
      (∀ s, 0 ≤ abpPositiveCutoff ε s ∧ abpPositiveCutoff ε s ≤ 1) ∧
      (∀ s, s ≤ ε / 2 → abpPositiveCutoff ε s = 0) ∧
      (∀ s, ε ≤ s → abpPositiveCutoff ε s = 1) := by
  refine ⟨Real.smoothTransition.contDiff.comp (by fun_prop),?_,?_,?_⟩
  · intro s
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · intro s hs
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hε.le
    linarith
  · intro s hs
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hε]
    linarith

/-- A positive Green density with its source norm bound gives the potential estimate. -/
theorem abp_potential_holder {E : Type*} [MeasurableSpace E]
    (μ Γ : Measure E) (G g : E → ℝ) {q p K : ℝ} (hpq : q.HolderConjugate p)
    (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hΓ : Γ = μ.withDensity (fun x => ENNReal.ofReal (G x)))
    (hGq : MemLp G (ENNReal.ofReal q) μ) (hgp : MemLp g (ENNReal.ofReal p) μ)
    (hbound : (eLpNorm G (ENNReal.ofReal q) μ).toReal ≤ K) :
    ∫ x, g x ∂Γ ≤ K * (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
  rw [hΓ,integral_withDensity_eq_integral_toReal_smul (hG.ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have heq : (fun x => (ENNReal.ofReal (G x)).toReal • g x) = fun x => G x * g x := by
    simp_all
  rw [heq]
  have hnn : ∀ᵐ x ∂μ, 0 ≤ G x := Filter.Eventually.of_forall hG0
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hnn hg0 hGq hgp
  rw [← abp_eLpNorm_toReal_nonneg hpq.pos hGq hnn,
    ← abp_eLpNorm_toReal_nonneg hpq.symm.pos hgp hg0] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hbound ENNReal.toReal_nonneg)

/-- The continuous defect and its positive-set cutoff have the source a.e. domination. -/
theorem abp_defect_cutoff {d : ℕ} {Q : Set (KineticPoint d)} (hQ : MeasurableSet Q)
    (A : FullKineticCoefficient d) (u g₀ : KineticPoint d → ℝ)
    (hu : IsKineticC112On u Q)
    (hA : ContinuousOn (fun P => A P.time P.position P.velocity) Q)
    (hg₀0 : ∀ P ∈ Q, 0 ≤ g₀ P)
    (hsub : ∀ᵐ P ∂(volume.restrict Q), -g₀ P ≤ forwardKineticOperator A u P)
    (ε : ℝ) (hε : 0 < ε) :
    let g := fun P => max (-forwardKineticOperator A u P) 0
    ContinuousOn g Q ∧ (∀ P, 0 ≤ g P) ∧
      (∀ P, 0 ≤ forwardKineticOperator A u P + g P) ∧
      (∀ᵐ P ∂(volume.restrict Q), 0 ≤ abpPositiveCutoff ε (u P) * g P ∧
        abpPositiveCutoff ε (u P) * g P ≤ {z | 0 < u z}.indicator g₀ P) := by
  have hcut := abpPositiveCutoff_spec hε
  refine ⟨(continuousOn_forwardKineticOperator hu A hA).neg.sup continuousOn_const,
    fun P => le_max_right _ _,fun P => ?_,?_⟩
  · grind
  · filter_upwards [hsub,ae_restrict_mem hQ] with P hP hPQ
    refine ⟨mul_nonneg (hcut.2.1 _).1 (le_max_right _ _),?_⟩
    by_cases hpos : 0 < u P
    · rw [indicator_of_mem (show P ∈ {z | 0 < u z} from hpos)]
      exact (mul_le_of_le_one_left (le_max_right _ _) (hcut.2.1 _).2).trans (max_le (by linarith) (hg₀0 P hPQ))
    · rw [indicator_of_notMem (show P ∉ {z | 0 < u z} from hpos),
        hcut.2.2.1 _ (by linarith),zero_mul]

/-- Constants belong to the exact anisotropic kinetic classical class on every set. -/
theorem comparison_regular_const {d : ℕ} (c : ℝ) (D : Set (KineticPoint d)) :
    IsKineticC112On (fun _ => c) D := by
  refine ⟨continuousOn_const,fun _ _ => differentiableAt_const c,
    fun _ _ => contDiffAt_const,fun _ _ => contDiffAt_const,?_,?_,?_,?_⟩
  · rw [funext fun P => (comparison_const_formulas c P).1]
    exact continuousOn_const
  · rw [funext fun P => (comparison_const_formulas c P).2.1]
    exact continuousOn_const
  · rw [funext fun P => (comparison_const_formulas c P).2.2.1]
    exact continuousOn_const
  · rw [funext fun P => (comparison_const_formulas c P).2.2.2]
    exact continuousOn_const

/-- The general forward kinetic operator annihilates constants. -/
theorem comparison_forwardOperator_const {d : ℕ}
    (A : FullKineticCoefficient d) (c : ℝ) (P : KineticPoint d) :
    forwardKineticOperator A (fun _ => c) P = 0 := by
  obtain ⟨ht,hx,_,hv⟩ := comparison_const_formulas c P
  rw [forwardKineticOperator_apply,ht,hx,hv]
  simp [vecDot]

end KineticAleksandrovChallenge
