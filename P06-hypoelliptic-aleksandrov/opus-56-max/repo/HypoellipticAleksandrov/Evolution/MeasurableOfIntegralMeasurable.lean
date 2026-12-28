module

public import HypoellipticAleksandrov.Definitions
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.UrysohnsLemma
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
public import HypoellipticAleksandrov.Evolution.TerminalValue
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.Algebra.Indicator

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal MatrixOrder Matrix.Norms.Elementwise CompactlySupported Convolution Pointwise ContDiff BoundedContinuousFunction ProbabilityTheory

namespace KineticAleksandrovChallenge

open CompactlySupportedContinuousMap in
/-- Two functionals bounded by the sup norm and agreeing on a uniformly dense family agree. -/
theorem eq_of_bounded_of_dense {X : Type*} [TopologicalSpace X] {P : Type*} (T : P → C_c(X, ℝ))
    (ℓ₁ ℓ₂ : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (h₁ : ∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) → |ℓ₁ f| ≤ c)
    (h₂ : ∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) → |ℓ₂ f| ≤ c)
    (hagree : ∀ F, ℓ₁ (T F) = ℓ₂ (T F))
    (hdense : ∀ f : C_c(X, ℝ), ∀ ε , 0 < ε → ∃ F, ∀ x, |T F x - f x| ≤ ε) :
    ℓ₁ = ℓ₂ := by
  refine LinearMap.ext fun f => ?_
  have key : ∀ ε , 0 < ε → |ℓ₁ f - ℓ₂ f| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨F, hF⟩ := hdense f ε hε
    have e₁ := h₁ (f - T F) ε hε.le (fun x => by
      rw [CompactlySupportedContinuousMap.sub_apply, abs_sub_comm]; exact hF x)
    have e₂ := h₂ (f - T F) ε hε.le (fun x => by
      rw [CompactlySupportedContinuousMap.sub_apply, abs_sub_comm]; exact hF x)
    grind
  have : |ℓ₁ f - ℓ₂ f| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / 2) (half_pos hε)
    linarith
  grind

open CompactlySupportedContinuousMap in
/-- The inclusion of `C_c(X, ℝ)` into bounded continuous functions, as a linear map. -/
def ccToBcfLinear {X : Type*} [TopologicalSpace X] : C_c(X, ℝ) →ₗ[ℝ] (X →ᵇ ℝ) where
  toFun f := f.toBoundedContinuousFunction
  map_add' f g := by rfl
  map_smul' c f := by rfl

open CompactlySupportedContinuousMap in
/-- The sup norm of a compactly supported continuous function, as a seminorm. -/
def ccSupSeminorm {X : Type*} [TopologicalSpace X] : Seminorm ℝ C_c(X, ℝ) :=
  (normSeminorm ℝ (X →ᵇ ℝ)).comp ccToBcfLinear

open CompactlySupportedContinuousMap in
/-- A compactly supported function is pointwise bounded by its sup seminorm. -/
theorem abs_apply_le_ccSupSeminorm {X : Type*} [TopologicalSpace X] (f : C_c(X, ℝ)) (x : X) : |f x| ≤ ccSupSeminorm f :=
  BoundedContinuousFunction.norm_coe_le_norm (f.toBoundedContinuousFunction) x

open CompactlySupportedContinuousMap in
/-- The sup seminorm is nonnegative. -/
theorem ccSupSeminorm_nonneg {X : Type*} [TopologicalSpace X] (f : C_c(X, ℝ)) : 0 ≤ ccSupSeminorm f :=
  norm_nonneg (f.toBoundedContinuousFunction)

open CompactlySupportedContinuousMap in
/-- Positive extension from a dense probe family closed under squaring. -/
theorem exists_positive_extension_of_dense {X : Type*} [TopologicalSpace X] {P : Type*} [AddCommGroup P] [Module ℝ P]
    (T : P →ₗ[ℝ] C_c(X, ℝ)) (s : P →ₗ[ℝ] ℝ)
    (hbd : ∀ F c, 0 ≤ c → (∀ x, |T F x| ≤ c) → |s F| ≤ c)
    (hpos : ∀ F, (∀ x, 0 ≤ T F x) → 0 ≤ s F)
    (hsq : ∀ F, ∃ G, T G = T F * T F)
    (hdense : ∀ f : C_c(X, ℝ), ∀ ε , 0 < ε → ∃ F, ∀ x, |T F x - f x| ≤ ε) :
    ∃ ℓ : C_c(X, ℝ) →ₚ[ℝ] ℝ,
      (∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) → |ℓ f| ≤ c) ∧ ∀ F, ℓ (T F) = s F := by
  have hker : LinearMap.ker T ≤ LinearMap.ker s := by
    intro F hF
    have hT : T F = 0 := hF
    have := hbd F 0 le_rfl (fun x => by simp [hT])
    exact abs_nonpos_iff.mp this
  let ℓ₀ :=
    ((LinearMap.ker T).liftQ s hker).comp T.quotKerEquivRange.symm.toLinearMap
  have hℓ₀ : ∀ F, ℓ₀ ⟨T F, LinearMap.mem_range_self T F⟩ = s F := by
    aesop
  have hp : ∀ d , ℓ₀ d ≤ ccSupSeminorm (d : C_c(X, ℝ)) := by
    rintro ⟨_, F, rfl⟩
    rw [hℓ₀ F]
    exact (le_abs_self _).trans
      (hbd F _ (ccSupSeminorm_nonneg _) (abs_apply_le_ccSupSeminorm _))
  obtain ⟨g, hg, hgp⟩ := Module.Dual.exists_extension_of_le_seminorm_real
    (LinearMap.range T) ℓ₀ hp
  have hgT : ∀ F, g (T F) = s F := fun F => by
    grind
  have hgbd : ∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) → |g f| ≤ c := fun f c hc h =>
    (hgp f).trans ((BoundedContinuousFunction.norm_le hc).2 h)
  have hgpos : ∀ f , (∀ x, 0 ≤ f x) → 0 ≤ g f := by
    intro f hf
    let k := f.compLeft ⟨Real.sqrt, Real.continuous_sqrt⟩
    have hk := compLeft_apply (g := ⟨Real.sqrt, Real.continuous_sqrt⟩) (by simp) f
    have hkk : ∀ x, k x * k x = f x := fun x => by
      rw [hk]; exact Real.mul_self_sqrt (hf x)
    set M := ccSupSeminorm k with hM
    have hM0 : 0 ≤ M := ccSupSeminorm_nonneg _
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := min 1 (ε / (2 * M + 1)) with hδ
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδε : δ * (2 * M + 1) ≤ ε := by
      have : δ ≤ ε / (2 * M + 1) := min_le_right _ _
      calc δ * (2 * M + 1) ≤ ε / (2 * M + 1) * (2 * M + 1) :=
            mul_le_mul_of_nonneg_right this (by linarith)
        _ = ε := by field_simp
    obtain ⟨F, hF⟩ := hdense k δ (lt_min one_pos (div_pos hε (by linarith)))
    obtain ⟨G, hG⟩ := hsq F
    have hGx : ∀ x, T G x = T F x * T F x := fun x => by rw [hG]; rfl
    have hbound : ∀ x, |f x - T G x| ≤ δ * (2 * M + 1) := by
      intro x
      have h1 := hF x
      have h2 := abs_apply_le_ccSupSeminorm k x
      have h3 : |T F x + k x| ≤ 2 * M + 1 := by
        grind
      have h4 : f x - T G x = (k x - T F x) * (k x + T F x) := by
        rw [hGx, ← hkk x]; ring
      rw [h4, abs_mul, abs_sub_comm, add_comm]
      gcongr
    have hgGp : 0 ≤ g (T G) := by
      rw [hgT]; exact hpos G (fun x => by rw [hGx]; exact mul_self_nonneg _)
    have hsplit : g f = g (T G) + g (f - T G) := by simp
    have hneg := (neg_le_neg ((hgbd (f - T G) (δ * (2 * M + 1)) (by positivity) (fun x => by
        rw [CompactlySupportedContinuousMap.sub_apply]; exact hbound x)).trans hδε)).trans (neg_abs_le _)
    linarith
  exact ⟨PositiveLinearMap.mk₀ g (fun f hf =>
    hgpos f (fun x => by simpa using (CompactlySupportedContinuousMap.le_def.1 hf) x)), hgbd, hgT⟩

/-- The datum of a probe is a smooth compactly supported terminal datum. -/
theorem terminalProbeDatum_isSmoothCompact {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ} (F : terminalProbeSubmodule Ω γ τ) :
    IsSmoothCompactTerminalDatum Ω γ τ (terminalProbeDatum F) := F.2

/-- Every smooth compactly supported terminal datum is the datum of a probe. -/
def terminalProbeOfDatum {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ} (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) : terminalProbeSubmodule Ω γ τ :=
  ⟨F.1, hF⟩

open Metric in
open Function in
/-- Smooth uniform approximation of a compactly supported continuous function on an open
subset by a smooth function with compact support inside the subset. -/
theorem exists_smooth_compactSupport_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E} (hU : IsOpen U) (f : C_c(U, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      ∀ x : U, |φ x - f x| ≤ ε := by
  set g := Subtype.val.extend f 0 with hg
  obtain ⟨hgc, hgs⟩ : Continuous (Subtype.val.extend (f : U → ℝ) 0) ∧
        HasCompactSupport (Subtype.val.extend (f : U → ℝ) 0) := ⟨f.hasCompactSupport.continuous_extend_zero hU f.continuous,
      f.hasCompactSupport.extend_zero continuous_subtype_val⟩
  have hgx : ∀ x : U, g x = f x := Subtype.val_injective.extend_apply _ _
  set K := Subtype.val '' tsupport f with hKdef
  have hKc := f.hasCompactSupport.isCompact.image continuous_subtype_val
  have hKU : K ⊆ U := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hgK :=
    f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val
  obtain ⟨δ0, hδ0, hthick⟩ := hKc.exists_cthickening_subset_open hU hKU
  obtain ⟨δ1, hδ1, hδ1g⟩ := Metric.uniformContinuous_iff.mp
    (hgs.uniformContinuous_of_continuous hgc) ε hε
  set r := min δ0 δ1 with hr
  have hrpos := lt_min hδ0 hδ1
  set φb : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hrpos, half_lt_self hrpos⟩ with hφb
  set μ : Measure E := Measure.addHaar with hμ
  have hgloc : LocallyIntegrable g μ := hgc.locallyIntegrable
  have hconv_smooth : ContDiff ℝ (⊤ : ℕ∞) ((φb.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) :=
    φb.hasCompactSupport_normed.contDiff_convolution_left _ φb.contDiff_normed hgloc
  have hconv_supp : HasCompactSupport ((φb.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) :=
    φb.hasCompactSupport_normed.convolution _ hgs
  have hSc :=
    (isCompact_closedBall 0 r).add hKc
  have hts : tsupport ((φb.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) ⊆
      closedBall 0 r + K := by
    refine closure_minimal ?_ hSc.isClosed
    refine (support_convolution_subset _).trans (add_subset_add ?_ ?_)
    · exact subset_tsupport _ |>.trans (φb.tsupport_normed_eq ).subset
    · exact subset_tsupport _ |>.trans hgK
  refine ⟨_, hconv_smooth, hconv_supp, ?_, ?_⟩
  · refine hts.trans ?_
    rintro _ ⟨a, ha, k, hk, rfl⟩
    refine hthick (mem_cthickening_of_dist_le (a + k) k δ0 K hk ?_)
    have : dist (a + k) k = ‖a‖ := by simp
    rw [this]
    exact (mem_closedBall_zero_iff.mp ha).trans (min_le_left _ _)
  · intro x
    rw [← hgx x]
    have := φb.dist_normed_convolution_le (μ := μ) (x₀ := (x : E))
      hgc.aestronglyMeasurable (fun y hy => (hδ1g (lt_of_lt_of_le (mem_ball.mp hy)
        (min_le_right _ _))).le)
    rw [Real.dist_eq] at this
    exact this

/-- Smooth probes are uniformly dense among compactly supported continuous tests on the open
fiber (the terminal functional in the `C_c` form). -/
theorem exists_terminalProbe_close {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ} (hΩ : IsOpen Ω) (f : C_c(EvolutionState Ω γ τ, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F , ∀ x, |terminalProbeCcLinear F x - f x| ≤ ε := by
  obtain ⟨F, hF, hFf⟩ : ∃ F ,
        IsSmoothCompactTerminalDatum Ω γ τ F ∧
        ∀ p , |F p.1 - f p| ≤ ε := by
    obtain ⟨φ, hφs, hφc, hφU, hφε⟩ := exists_smooth_compactSupport_close ((isOpen_movingDomain hΩ τ).prod isOpen_univ) f ε hε
    have hcont := hφs.continuous
    obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hcont
    refine ⟨⟨φ, hcont.measurable, ⟨max C 0, le_max_right _ _,
      fun x => (hC x).trans (le_max_left _ _)⟩⟩, ⟨hφs, hφc, hφU⟩, hφε⟩
  exact ⟨terminalProbeOfDatum F hF, hFf⟩

/-- A probe vanishes outside the terminal fiber. -/
theorem terminalProbe_apply_eq_zero {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ} (F : terminalProbeSubmodule Ω γ τ)
    {q : EvolutionAmbientState n} (hq : q ∉ evolutionStateSet Ω γ τ) : F.1 q = 0 := by
  by_contra h
  exact hq (F.2.2.2 (subset_tsupport _ h))

/-- A probe is bounded by `c` everywhere iff its restriction to the fiber is. -/
theorem terminalProbe_abs_le {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ} {F : terminalProbeSubmodule Ω γ τ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x , |terminalProbeCc F x| ≤ c) (q : EvolutionAmbientState n) :
    |F.1 q| ≤ c := by
  by_cases hq : q ∈ evolutionStateSet Ω γ τ
  · simp_all
  · rw [terminalProbe_apply_eq_zero F hq]; simpa using hc

/-- A probe is nonnegative everywhere iff its restriction to the fiber is. -/
theorem terminalProbe_nonneg {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ} {F : terminalProbeSubmodule Ω γ τ}
    (h : ∀ x , 0 ≤ terminalProbeCc F x) (q : EvolutionAmbientState n) :
    0 ≤ F.1 q := by
  by_cases hq : q ∈ evolutionStateSet Ω γ τ
  · simp_all
  · rw [terminalProbe_apply_eq_zero F hq]

/-- Squares of probes are probes, and restrict to the pointwise square. -/
theorem exists_terminalProbe_sq {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ} (F : terminalProbeSubmodule Ω γ τ) :
    ∃ G ,
      terminalProbeCcLinear G = terminalProbeCcLinear F * terminalProbeCcLinear F := by
  refine ⟨⟨F.1 * F.1, F.2.1.mul F.2.1, F.2.2.1.mul_left,
    (tsupport_mul_subset_left ).trans F.2.2.2⟩, ?_⟩
  ext x
  rfl

/-- Real multiples of classical terminal solutions solve the problem for the scaled data. -/
theorem IsClassicalTerminalSolution.smul {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} {τ : ℝ} (hΩ : IsOpen Ω) (hγ : Continuous γ) (c : ℝ)
    {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) :
    IsClassicalTerminalSolution Ω γ B b τ (c • F) (fun q => c * u q) := by
  refine ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ (c • F) _).1 ?_)
  obtain ⟨⟨C, hC0, hC⟩, hc, hs, hop, ht, hl⟩ := ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu)
  refine ⟨⟨|c| * C, mul_nonneg (abs_nonneg c) hC0, fun p hp => ?_⟩,
    continuousOn_const.mul hc, contDiffOn_const.mul hs, ?_, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC p hp) (abs_nonneg c)
  · intro p hp
    rw [viscousTransportedOperator_const_mul c (IsClassicalViscousTerminalSolution.isSliceRegularAt hΩ hγ
      ⟨⟨C, hC0, hC⟩, hc, hs, hop, ht, hl⟩ hp), hop p hp]
    simp
  · simp_all
  grind

/-- The chosen value is the value of some classical terminal solution. -/
theorem terminalValue_spec {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ u ,
      IsClassicalTerminalSolution Ω γ B b τ F u ∧
      u ⟨σ, p.1.1, p.1.2⟩ = terminalValue hev σ τ hστ p F hF :=
  (exists_unique_terminalValue hev
    σ τ hστ p F hF).choose_spec.1

/-- Comparison of classical terminal solutions with ordered data. -/
theorem IsClassicalTerminalSolution.le_of_le {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} {τ : ℝ} {lam Lam : ℝ} (hΩ : IsOpen Ω)
    (hγ : Continuous γ) (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} (hb : HasEuclideanLipschitzDrift Lb b)
    {F₁ F₂ : BoundedBorel (EvolutionAmbientState n)} {u₁ u₂ : KineticPoint n → ℝ}
    (h₁ : IsClassicalTerminalSolution Ω γ B b τ F₁ u₁)
    (h₂ : IsClassicalTerminalSolution Ω γ B b τ F₂ u₂)
    (hF : ∀ y z, y ∈ closure (movingDomain Ω γ τ) → F₁ (y, z) ≤ F₂ (y, z)) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, u₁ p ≤ u₂ p :=
  classical_comparison hΩ hγ hlam hB hb le_rfl zero_le_one
    ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F₁ u₁).2 h₁)
    ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F₂ u₂).2 h₂) hF

/-- The terminal point value is nonnegative on nonnegative data. -/
theorem terminalValue_nonneg {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) (hpos : ∀ q, 0 ≤ F q) :
    0 ≤ terminalValue hev σ τ hστ p F hF := by
  obtain ⟨u, hu, hu'⟩ := terminalValue_spec hev σ τ hστ p F hF
  have hle := IsClassicalTerminalSolution.le_of_le (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ)
    hev.hγ.1 hev.hlam hev.hB_ell hev.hb_lipschitz (IsClassicalTerminalSolution.smul (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ)
    hev.hγ.1 0 hu) hu (fun y z _ => by
      simp_all) _ (mk_mem_evolutionPastClosedCylinder hστ p)
  linarith

/-- The chosen value equals the value of every classical terminal solution. -/
theorem terminalValue_eq_of_solution {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F)
    (u : KineticPoint n → ℝ)
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) :
    terminalValue hev σ τ hστ p F hF = u ⟨σ, p.1.1, p.1.2⟩ :=
  ((exists_unique_terminalValue hev
    σ τ hστ p F hF).choose_spec.2 _ ⟨u, hu, rfl⟩).symm

/-- Sums of smooth compactly supported terminal data are smooth compactly supported data. -/
theorem IsSmoothCompactTerminalDatum.add {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ} {F G : BoundedBorel (EvolutionAmbientState n)}
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) (hG : IsSmoothCompactTerminalDatum Ω γ τ G) :
    IsSmoothCompactTerminalDatum Ω γ τ (F + G) :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1,
    (tsupport_add F G).trans (union_subset hF.2.2 hG.2.2)⟩

/-- Real multiples of smooth compactly supported terminal data are such data. -/
theorem IsSmoothCompactTerminalDatum.smul {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ} (c : ℝ) {F : BoundedBorel (EvolutionAmbientState n)}
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    IsSmoothCompactTerminalDatum Ω γ τ (c • F) :=
  ⟨contDiff_const.smul hF.1, hF.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ => c) F).trans hF.2.2⟩

/-- Sums of classical terminal solutions solve the problem for the summed data. -/
theorem IsClassicalTerminalSolution.add {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} {τ : ℝ} (hΩ : IsOpen Ω) (hγ : Continuous γ)
    {F G : BoundedBorel (EvolutionAmbientState n)} {u v : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u)
    (hv : IsClassicalTerminalSolution Ω γ B b τ G v) :
    IsClassicalTerminalSolution Ω γ B b τ (F + G) (fun q => u q + v q) := by
  refine ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ (F + G) _).1 ?_)
  obtain ⟨⟨C₁, hC₁0, hC₁⟩, hc₁, hs₁, hop₁, ht₁, hl₁⟩ := ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu)
  obtain ⟨⟨C₂, hC₂0, hC₂⟩, hc₂, hs₂, hop₂, ht₂, hl₂⟩ := ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ G v).2 hv)
  refine ⟨⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun p hp => ?_⟩, hc₁.add hc₂, hs₁.add hs₂, ?_, ?_, ?_⟩
  · grind
  · intro p hp
    rw [viscousTransportedOperator_add (IsClassicalViscousTerminalSolution.isSliceRegularAt hΩ hγ
      ⟨⟨C₁, hC₁0, hC₁⟩, hc₁, hs₁, hop₁, ht₁, hl₁⟩ hp) (IsClassicalViscousTerminalSolution.isSliceRegularAt hΩ hγ
      ⟨⟨C₂, hC₂0, hC₂⟩, hc₂, hs₂, hop₂, ht₂, hl₂⟩ hp), hop₁ p hp, hop₂ p hp]
    simp
  · simp_all
  grind

/-- The terminal point value is homogeneous in the datum. -/
theorem terminalValue_smul {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) (c : ℝ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    terminalValue hev σ τ hστ p (c • F) (hF.smul c) = c * terminalValue hev σ τ hστ p F hF := by
  obtain ⟨u, hu, hu'⟩ := terminalValue_spec hev σ τ hστ p F hF
  rw [terminalValue_eq_of_solution hev σ τ hστ p (c • F)
    (hF.smul c) _ (IsClassicalTerminalSolution.smul
      (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ) hev.hγ.1 c hu)]
  grind

/-- The terminal point value depends only on the datum, not on the smoothness proof or the
presentation of the datum. -/
theorem terminalValue_congr {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    {F G : BoundedBorel (EvolutionAmbientState n)} (h : F = G)
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) (hG : IsSmoothCompactTerminalDatum Ω γ τ G) :
    terminalValue hev σ τ hστ p F hF = terminalValue hev σ τ hστ p G hG := by
  grind

/-- The terminal point value as a linear functional on smooth compactly supported probes. -/
def terminalProbeValue {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    terminalProbeSubmodule Ω γ τ →ₗ[ℝ] ℝ where
  toFun F := terminalValue hev σ τ hστ p (terminalProbeDatum F) F.2
  map_add' F G := by
    refine (terminalValue_congr hev σ τ hστ p
      (BoundedBorel.ext fun _ => rfl) (terminalProbeDatum_isSmoothCompact (F + G))
      ((terminalProbeDatum_isSmoothCompact F).add
        (terminalProbeDatum_isSmoothCompact G))).trans ?_
    -- The terminal point value is additive in the datum.
    show terminalValue hev σ τ hστ p ((terminalProbeDatum F) + (terminalProbeDatum G)) ((terminalProbeDatum_isSmoothCompact F).add (terminalProbeDatum_isSmoothCompact G)) = terminalValue hev σ τ hστ p (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F) + terminalValue hev σ τ hστ p (terminalProbeDatum G) (terminalProbeDatum_isSmoothCompact G)
    obtain ⟨u, hu, hu'⟩ := terminalValue_spec hev σ τ hστ p (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)
    obtain ⟨v, hv, hv'⟩ := terminalValue_spec hev σ τ hστ p (terminalProbeDatum G) (terminalProbeDatum_isSmoothCompact G)
    rw [terminalValue_eq_of_solution hev σ τ hστ p ((terminalProbeDatum F) + (terminalProbeDatum G))
      ((terminalProbeDatum_isSmoothCompact F).add (terminalProbeDatum_isSmoothCompact G)) _ (IsClassicalTerminalSolution.add
        (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ) hev.hγ.1 hu hv)]
    linarith
  map_smul' c F := by
    refine (terminalValue_congr hev σ τ hστ p
       
      (BoundedBorel.ext fun _ => rfl) (terminalProbeDatum_isSmoothCompact (c • F))
      ((terminalProbeDatum_isSmoothCompact F).smul c)).trans ?_
    exact terminalValue_smul hev σ τ hστ p c _ (terminalProbeDatum_isSmoothCompact F)

/-- For each source state, the terminal point value extends uniquely to a positive
linear functional on `C_c` of the open terminal fiber, bounded by the sup norm. -/
theorem exists_unique_terminalFunctional {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    ∃! ℓ : C_c(EvolutionState Ω γ τ, ℝ) →ₚ[ℝ] ℝ,
      (∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) →
        |ℓ f| ≤ c) ∧
      ∀ F
        hF
        f,
        (∀ q, f q = F q.1) → ℓ f = terminalValue hev σ τ hστ p F hF := by
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hev.hΩ
  -- The terminal point value is bounded by every uniform bound of the datum.
  obtain ⟨ℓ, hbd, hℓ⟩ := exists_positive_extension_of_dense
    (terminalProbeCcLinear )
    (terminalProbeValue hev σ τ hστ p)
    (fun F c hc h => (by
        obtain ⟨u, hu, hbd, -⟩ := hev.hEx τ (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)
        rw [terminalValue_eq_of_solution hev σ τ hστ p (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F) u hu]
        exact hbd c hc (terminalProbe_abs_le hc h) _ (mk_mem_evolutionPastClosedCylinder hστ p) : |terminalValue hev σ τ hστ p (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)| ≤ c))
    (fun F h => terminalValue_nonneg hev σ τ hστ p _ (terminalProbeDatum_isSmoothCompact F)
      (terminalProbe_nonneg h))
    exists_terminalProbe_sq
    (fun f ε hε => exists_terminalProbe_close hΩo f ε hε)
  have hprobe : ∀ F
      hF f,
      (∀ q, f q = F q.1) → ℓ f = terminalValue hev σ τ hστ p F hF := by
    intro F hF f hf
    have hfeq : f = terminalProbeCcLinear (terminalProbeOfDatum F hF) :=
      CompactlySupportedContinuousMap.ext hf
    rw [hfeq, hℓ]
    rfl
  refine ⟨ℓ, ⟨hbd, hprobe⟩, ?_⟩
  rintro ℓ' ⟨hbd', hprobe'⟩
  exact PositiveLinearMap.ext (LinearMap.congr_fun (eq_of_bounded_of_dense (terminalProbeCcLinear )
      ℓ'.toLinearMap ℓ.toLinearMap hbd' hbd (fun F => (hprobe' (terminalProbeDatum F) F.2 (terminalProbeCcLinear F) (fun q => rfl)).trans (hprobe (terminalProbeDatum F) F.2 (terminalProbeCcLinear F) (fun q => rfl)).symm)
      (fun f ε hε => exists_terminalProbe_close hΩo f ε hε)))

/-- The unique positive terminal functional at the source state `p`, chosen from the
`∃!` statement `exists_unique_terminalFunctional`. -/
def terminalFunctional {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    C_c(EvolutionState Ω γ τ, ℝ) →ₚ[ℝ] ℝ :=
  (exists_unique_terminalFunctional hev σ τ hστ p).choose

/-- The open state fiber is locally compact. -/
theorem locallyCompactSpace_evolutionState {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ} (hΩ : IsOpen Ω) :
    LocallyCompactSpace (EvolutionState Ω γ τ) :=
  ((isOpen_movingDomain hΩ τ).prod isOpen_univ).locallyCompactSpace

/-- The Riesz measure on the open terminal fiber of the terminal functional of the source
state `p` (the terminal functional and `RealRMK.rieszMeasure`). -/
def terminalFiberRieszMeasure {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    Measure (EvolutionState Ω γ τ) :=
  have := locallyCompactSpace_evolutionState (γ := γ) (τ := τ)
    (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ)
  RealRMK.rieszMeasure (terminalFunctional hev σ τ hστ p)

/-- The chosen functional is sup-norm bounded and reproduces the point value on
every smooth compactly supported probe. -/
theorem terminalFunctional_spec {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    (∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) →
      |terminalFunctional hev σ τ hστ p f| ≤ c) ∧
      ∀ F
        hF
        f,
        (∀ q, f q = F q.1) →
          terminalFunctional hev σ τ hστ p f =
            terminalValue hev σ τ hστ p F hF :=
  (exists_unique_terminalFunctional hev σ τ hστ p).choose_spec.1

/-- The state fiber is measurable for an open base domain. -/
theorem measurableSet_evolutionStateSet_of_isOpen {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ} (hΩ : IsOpen Ω) :
    MeasurableSet (evolutionStateSet Ω γ τ) :=
  ((isOpen_movingDomain hΩ τ).prod isOpen_univ).measurableSet

/-- The push-forward of a measure on a measurable subtype is supported on the subtype. -/
theorem map_subtype_val_restrict {α : Type*} [MeasurableSpace α] {U : Set α}
    (hU : MeasurableSet U) (ν : Measure U) :
    (ν.map Subtype.val).restrict U = ν.map Subtype.val := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.restrict_apply hA, Measure.map_apply measurable_subtype_coe (hA.inter hU),
    Measure.map_apply measurable_subtype_coe hA]
  simp

/-- The Riesz measure of the terminal functional has mass at most one. -/
theorem terminalFiberRieszMeasure_univ_le_one {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) :
    terminalFiberRieszMeasure hev σ τ hστ p univ ≤ 1 :=
  have := locallyCompactSpace_evolutionState (γ := γ) (τ := τ)
    (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ)
  (by
      have hreg := RealRMK.regular_rieszMeasure (terminalFunctional hev σ τ hστ p)
      rw [(MeasureTheory.Measure.Regular.innerRegular).measure_eq_iSup isOpen_univ]
      refine iSup_le fun K => iSup_le fun _ => iSup_le fun hKc => ?_
      obtain ⟨f, hf1, hfc, -, hf01⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hKc isOpen_univ (subset_univ K)
      let g : C_c((evolutionStateSet Ω γ τ), ℝ) := ⟨f, hfc⟩
      have hg : ∀ x, 0 ≤ g x := fun x => (hf01 x).1
      refine (RealRMK.rieszMeasure_le_of_eq_one (terminalFunctional hev σ τ hστ p) hg hKc fun x hx => hf1 hx).trans ?_
      have hb := (terminalFunctional_spec hev σ τ hστ p).1 g 1 zero_le_one fun x => by
        rw [abs_of_nonneg (hg x)]; exact (hf01 x).2
      calc ENNReal.ofReal ((terminalFunctional hev σ τ hστ p) g) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (le_of_abs_le hb)
        _ = 1 := ENNReal.ofReal_one : RealRMK.rieszMeasure (terminalFunctional hev σ τ hστ p) univ ≤ 1)

/-- The integral of a `C_c` test against the Riesz measure is the value of the functional. -/
theorem integral_terminalFiberRieszMeasure {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) (f : C_c(EvolutionState Ω γ τ, ℝ)) :
    ∫ x, f x ∂(terminalFiberRieszMeasure hev σ τ hστ p) =
      terminalFunctional hev σ τ hστ p f :=
  have := locallyCompactSpace_evolutionState (γ := γ) (τ := τ)
    (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ)
  RealRMK.integral_rieszMeasure (terminalFunctional hev σ τ hστ p) f

/-- The pushed-forward Riesz measure satisfies the characterization of the terminal measure. -/
theorem map_terminalFiberRieszMeasure_spec {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (q : EvolutionQuery Ω γ) :
    let ν := terminalFiberRieszMeasure hev
      q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩
    ν.map Subtype.val univ ≤ 1 ∧
      ((ν.map Subtype.val).restrict (evolutionStateSet Ω γ q.1.2.1) = ν.map Subtype.val) ∧
      ∀ F
        hF,
        (∫ x, F x ∂(ν.map Subtype.val)) =
          terminalValue hev q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩ F hF := by
  intro ν
  have hmass := terminalFiberRieszMeasure_univ_le_one hev
    q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    simpa using hmass
  · exact map_subtype_val_restrict (measurableSet_evolutionStateSet_of_isOpen
      (isOpen_of_isAdmissibleEvolutionDomain hev.hΩ)) ν
  · intro F hF
    rw [integral_map measurable_subtype_coe.aemeasurable F.measurable.aestronglyMeasurable]
    refine (integral_terminalFiberRieszMeasure hev
      q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩
      (terminalProbeCc (terminalProbeOfDatum F hF))).trans ((terminalFunctional_spec hev q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩).2 F hF _
      fun x => rfl)

/-- A subprobability measure with the integrals of the Riesz functional is the Riesz measure. -/
theorem eq_rieszMeasure_of_integral_eq {n : ℕ} {U : Set (EvolutionAmbientState n)} [LocallyCompactSpace U] (ℓ : C_c(U, ℝ) →ₚ[ℝ] ℝ)
    (μ' : Measure U) [IsFiniteMeasure μ'] (hint : ∀ f : C_c(U, ℝ), ∫ x, f x ∂μ' = ℓ f) :
    μ' = RealRMK.rieszMeasure ℓ :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f => by
    rw [hint f, RealRMK.integral_rieszMeasure]

/-- For every query there is exactly one subprobability measure on the ambient state,
supported on the open terminal fiber, whose integrals against smooth compactly supported probes
are the terminal point values. -/
theorem exists_unique_terminalMeasure {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (q : EvolutionQuery Ω γ) :
    ∃! μq : Measure (EvolutionAmbientState n),
      μq univ ≤ 1 ∧ (μq.restrict (evolutionStateSet Ω γ q.1.2.1) = μq) ∧
      ∀ F
        hF,
        (∫ x, F x ∂μq) =
          terminalValue hev q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩ F hF :=
  ⟨_, map_terminalFiberRieszMeasure_spec hev q,
    fun μ' h => by
        have hΩo := isOpen_of_isAdmissibleEvolutionDomain hev.hΩ
        have := locallyCompactSpace_evolutionState (γ := γ) (τ := q.1.2.1) hΩo
        have hU := measurableSet_evolutionStateSet_of_isOpen (γ := γ) (τ := q.1.2.1) hΩo
        set ν' : Measure (EvolutionState Ω γ q.1.2.1) := Measure.comap Subtype.val μ' with hν'
        have hmap : ν'.map Subtype.val = μ' := by
          rw [hν', map_comap_subtype_coe hU, h.2.1]
        have hmassν : ν' univ = μ' univ := by
          conv_rhs => rw [← hmap]
          rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
          simp
        have : IsFiniteMeasure ν' := ⟨by rw [hmassν]; exact h.1.trans_lt ENNReal.one_lt_top⟩
        have hreal : ν'.real univ ≤ 1 := by
          rw [Measure.real, hmassν]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h.1)
        let Λ :=
          CompactlySupportedContinuousMap.integralPositiveLinearMap ν'
        have hΛbd : ∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) →
            |Λ f| ≤ c := by
          intro f c hc h
          have := norm_integral_le_of_norm_le_const (μ := ν') (f := fun x => f x)
            (Filter.Eventually.of_forall fun x => by simpa using h x)
          calc |Λ f| = ‖∫ x, f x ∂ν'‖ := by simp [Λ, Real.norm_eq_abs]
            _ ≤ c * ν'.real univ := this
            _ ≤ c * 1 := mul_le_mul_of_nonneg_left hreal hc
            _ = c := mul_one c
        have hagree : ∀ F ,
            Λ.toLinearMap (terminalProbeCcLinear F) =
              (terminalFunctional hev q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩).toLinearMap
                (terminalProbeCcLinear F) := by
          intro F
          have h1 : Λ (terminalProbeCcLinear F) = ∫ x, (terminalProbeDatum F) x ∂μ' := by
            rw [← hmap, integral_map measurable_subtype_coe.aemeasurable
              (terminalProbeDatum F).measurable.aestronglyMeasurable]
            simp [Λ]
          have h2 := (terminalFunctional_spec hev q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩).2
            (terminalProbeDatum F) (terminalProbeDatum_isSmoothCompact F)
            (terminalProbeCcLinear F) fun x => rfl
          exact h1.trans ((h.2.2 _ (terminalProbeDatum_isSmoothCompact F)).trans h2.symm)
        have hlin := eq_of_bounded_of_dense (terminalProbeCcLinear )
          Λ.toLinearMap (terminalFunctional hev q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩).toLinearMap hΛbd
          (terminalFunctional_spec hev q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩).1 hagree
          (fun f ε hε => exists_terminalProbe_close hΩo f ε hε)
        have hν : ν' = terminalFiberRieszMeasure hev
            q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩ :=
          eq_rieszMeasure_of_integral_eq (terminalFunctional hev q.1.1 q.1.2.1 q.property.1 ⟨q.1.2.2, q.property.2⟩) ν'
            fun f => by
              have := LinearMap.congr_fun hlin f
              simpa [Λ] using this
        rw [← hmap, hν]⟩

/-- The terminal measure `μ q` of the query `q`, chosen from the `∃!` statement
`exists_unique_terminalMeasure`. -/
def terminalMeasure {n : ℕ} {lam Lam m L_b : ℝ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hev : EvolutionData lam Lam m L_b Ω γ B b) (q : EvolutionQuery Ω γ) : Measure (EvolutionAmbientState n) :=
  (exists_unique_terminalMeasure hev q).choose

open TopologicalSpace in
/-- Passing from `C_c` to bounded continuous functions: measurability of the integrals. -/
theorem measurable_integral_of_continuous_bounded {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {α : Type*} [MeasurableSpace α] (ν : α → Measure X)
    [∀ a, IsFiniteMeasure (ν a)]
    (H : ∀ f : C_c(X, ℝ), Measurable fun a => ∫ x, f x ∂ν a)
    (h : X → ℝ) (hc : Continuous h) (M : ℝ) (hM : ∀ x, |h x| ≤ M) :
    Measurable fun a => ∫ x, h x ∂ν a := by
  obtain ⟨φ, hφ01, hφlim⟩ : ∃ φ : ℕ → C_c(X, ℝ), (∀ j x, 0 ≤ φ j x ∧ φ j x ≤ 1) ∧
        ∀ x, Tendsto (fun j => φ j x) atTop (𝓝 1) := by
    let K := CompactExhaustion.choice X
    choose f hf1 hfc hfs hf01 using (fun j =>
      exists_continuousMap_one_of_isCompact_subset_isOpen (K.isCompact j) isOpen_interior
        (K.subset_interior_succ j))
    refine ⟨fun j => ⟨f j, hfc j⟩, fun j x => hf01 j x, fun x => ?_⟩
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
      _ = _ := mul_one _
  · refine Filter.Eventually.of_forall fun x => ?_
    have := (hφlim x).const_mul (h x)
    aesop

open TopologicalSpace in
/-- Measurability of the measures of closed sets. -/
theorem measurable_measure_closed {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {α : Type*} [MeasurableSpace α] [PseudoMetrizableSpace X] (ν : α → Measure X)
    [∀ a, IsFiniteMeasure (ν a)]
    (H : ∀ f : C_c(X, ℝ), Measurable fun a => ∫ x, f x ∂ν a)
    {C : Set X} (hC : IsClosed C) : Measurable fun a => ν a C := by
  refine measurable_of_tendsto_metrizable
    (fun n => ?_) (tendsto_pi_nhds.2 (fun a => HasOuterApproxClosed.tendsto_lintegral_apprSeq hC (ν a)))
  have hcont : Continuous fun x => ((hC.apprSeq n x : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (hC.apprSeq n).continuous
  have heq : ∀ a, ∫⁻ x, (hC.apprSeq n x) ∂ν a =
      ENNReal.ofReal (∫ x, (hC.apprSeq n x) ∂ν a) := by
    intro a
    rw [ofReal_integral_eq_lintegral_ofReal]
    · simp
    · exact (integrable_const 1).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, NNReal.abs_eq]
          exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hC n x)
    · exact Filter.Eventually.of_forall fun x => NNReal.coe_nonneg _
  simp_rw [heq]
  exact (measurable_integral_of_continuous_bounded ν H _ hcont 1 fun x => by
    rw [NNReal.abs_eq]; exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hC n x).ennreal_ofReal

open TopologicalSpace in
/-- A subprobability-kernel-shaped family is measurable once all `C_c` integrals are. -/
theorem measurable_of_integral_measurable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {α : Type*} [MeasurableSpace α] [PseudoMetrizableSpace X] (ν : α → Measure X)
    [∀ a, IsFiniteMeasure (ν a)]
    (H : ∀ f : C_c(X, ℝ), Measurable fun a => ∫ x, f x ∂ν a) : Measurable ν := by
  refine Measurable.measure_of_isPiSystem ?_ isPiSystem_isClosed
    (fun s hs => measurable_measure_closed ν H hs) (measurable_measure_closed ν H isClosed_univ)
  rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]

end KineticAleksandrovChallenge
