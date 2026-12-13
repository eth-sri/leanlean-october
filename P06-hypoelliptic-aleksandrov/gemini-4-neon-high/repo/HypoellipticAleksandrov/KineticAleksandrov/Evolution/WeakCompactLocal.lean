module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov

section
open Filter Set
open scoped Topology
/-- The collar profile `w(r₀ - √s)` with `w(t) = (1 - exp (-κ t)) / κ`. -/
def collarProfile (κ r₀ s : ℝ) : ℝ :=
  (1 - Real.exp (-κ * (r₀ - Real.sqrt s))) / κ

/-- First derivative of the collar profile in the squared distance. -/
theorem hasDerivAt_collarProfile {κ : ℝ} (hκ : κ ≠ 0) (r₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (collarProfile κ r₀) (-(Real.exp (-κ * (r₀ - Real.sqrt s)) /
      (2 * Real.sqrt s))) s := by
  have hsq := (Real.sqrt_pos.mpr hs).ne'
  have h1 := Real.hasDerivAt_sqrt hs.ne'
  have h2 := (h1.const_sub r₀).const_mul (-κ)
  have h3 := h2.exp
  have h4 := ((hasDerivAt_const s (1 : ℝ)).sub h3).div_const κ
  refine h4.congr_deriv ?_
  field_simp
  ring

/-- The first derivative of the collar profile. -/
theorem deriv_collarProfile {κ : ℝ} (hκ : κ ≠ 0) (r₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (collarProfile κ r₀) s =
      -(Real.exp (-κ * (r₀ - Real.sqrt s)) / (2 * Real.sqrt s)) :=
  (hasDerivAt_collarProfile hκ r₀ hs).deriv

/-- Second derivative of the collar profile in the squared distance. -/
theorem hasDerivAt_collarProfile_deriv {κ : ℝ} (hκ : κ ≠ 0) (r₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv (collarProfile κ r₀))
      (-(Real.exp (-κ * (r₀ - Real.sqrt s)) / (4 * s)) * (κ - 1 / Real.sqrt s)) s := by
  have hsq := (Real.sqrt_pos.mpr hs).ne'
  have h1 := Real.hasDerivAt_sqrt hs.ne'
  have h2 := (h1.const_sub r₀).const_mul (-κ)
  have h3 := h2.exp
  have h4 :=
    h1.const_mul 2
  have h5 := (h3.div h4 (by positivity)).neg
  have heq : deriv (collarProfile κ r₀) =ᶠ[𝓝 s]
      fun s => -(Real.exp (-κ * (r₀ - Real.sqrt s)) / (2 * Real.sqrt s)) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact deriv_collarProfile hκ r₀ ht
  refine (h5.congr_of_eventuallyEq heq).congr_deriv ?_
  have hs2 := Real.sq_sqrt hs.le
  generalize Real.sqrt s = ρ at *
  subst hs2
  field_simp
  ring

/-- The collar profile is `C²` away from the centre. -/
theorem contDiffAt_collarProfile (κ r₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 2 (collarProfile κ r₀) s := by
  have h1 : ContDiffAt ℝ 2 Real.sqrt s := contDiffAt_id.sqrt hs.ne'
  unfold collarProfile
  have h2 : ContDiffAt ℝ 2 (fun s => -κ * (r₀ - Real.sqrt s)) s :=
    contDiffAt_const.mul (contDiffAt_const.sub h1)
  exact (contDiffAt_const.sub h2.exp).div_const κ

/-- The second derivative of the collar profile. -/
theorem deriv_deriv_collarProfile {κ : ℝ} (hκ : κ ≠ 0) (r₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (deriv (collarProfile κ r₀)) s =
      -(Real.exp (-κ * (r₀ - Real.sqrt s)) / (4 * s)) * (κ - 1 / Real.sqrt s) :=
  (hasDerivAt_collarProfile_deriv hκ r₀ hs).deriv
end

section
open MeasureTheory Set Metric
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A smooth bump function with compact support inside the open set `V`, equal to one on the
compact set `K ⊆ V`, with values in `[0, 1]`. -/
theorem exists_smooth_bump_of_isCompact_subset_isOpen {K V : Set E} (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ V ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ∀ x ∈ K, f x = 1 := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  have hdisj :=
    disjoint_compl_left_iff_subset.2 (self_subset_thickening hδ K)
  obtain ⟨f, hfs, hfr, hf0, hf1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (n := (⊤ : ℕ∞)) (isOpen_thickening (δ := δ) (E := K)).isClosed_compl
    hK.isClosed hdisj
  have hsupp : Function.support f ⊆ thickening δ K := by
    intro x hx
    by_contra hxn
    exact hx ((hf0 x).1 hxn)
  have htsupp :=
    closure_minimal (hsupp.trans (thickening_subset_cthickening δ K)) isClosed_cthickening
  refine ⟨f, hfs, (hK.cthickening).of_isClosed_subset (isClosed_tsupport f) htsupp,
    htsupp.trans hδV, fun x => hfr ⟨x, rfl⟩, fun x hx => (hf1 x).1 hx⟩

/-- Domination criterion: a finite measure `ν` supported on the open set `U` is dominated by the
finite measure `μ` if the integral inequality holds for all smooth compactly supported
nonnegative `f` with `tsupport f ⊆ U`. -/
theorem measure_le_of_smooth_integral_le {U : Set E} (hU : IsOpen U) {ν μ : Measure E}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hν : ν.restrict U = ν)
    (h : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, 0 ≤ f x) → ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ) :
    ν ≤ μ := by
  have hopen : ∀ V : Set E, IsOpen V → V ⊆ U → ν V ≤ μ V := by
    intro V hV hVU
    rw [hV.measure_eq_iSup_isCompact ν]
    refine iSup_le fun K => iSup_le fun hKV => iSup_le fun hK => ?_
    obtain ⟨f, hfs, hfc, hfV, hf01, hfK⟩ := exists_smooth_bump_of_isCompact_subset_isOpen hK hV hKV
    have hcont := hfs.continuous
    have hnn : ∀ x, 0 ≤ f x := fun x => (hf01 x).1
    have hint_ν : Integrable f ν := hcont.integrable_of_hasCompactSupport hfc
    have hint_μ : Integrable f μ := hcont.integrable_of_hasCompactSupport hfc
    have hle := h f hfs hfc (hfV.trans hVU) hnn
    calc ν K = ∫⁻ x, K.indicator 1 x ∂ν := (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ K
        · simp [indicator_of_mem hx, hfK x hx]
        · simp [indicator_of_notMem hx]
      _ = ENNReal.ofReal (∫ x, f x ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hint_ν (Filter.Eventually.of_forall hnn)).symm
      _ ≤ ENNReal.ofReal (∫ x, f x ∂μ) := ENNReal.ofReal_le_ofReal hle
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hint_μ (Filter.Eventually.of_forall hnn)
      _ ≤ ∫⁻ x, V.indicator 1 x ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ V
        · simp only [indicator_of_mem hx, Pi.one_apply]
          calc ENNReal.ofReal (f x) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hf01 x).2
            _ = 1 := ENNReal.ofReal_one
        · have : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' => hx (hfV hx'))
          simp [this]
      _ = μ V := lintegral_indicator_one hV.measurableSet
  rw [Measure.le_iff]
  intro A hA
  have hνA : ν A = ν (A ∩ U) := by
    conv_lhs => rw [← hν]
    rw [Measure.restrict_apply hA]
  have hmain : ν (A ∩ U) ≤ μ (A ∩ U) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨W, hAW, hW, hμW⟩ := Set.exists_isOpen_lt_of_lt (A ∩ U) _ hlt
    have h1 : ν (A ∩ U) ≤ ν (W ∩ U) := measure_mono (subset_inter hAW inter_subset_right)
    have h2 : ν (W ∩ U) ≤ μ (W ∩ U) := hopen _ (hW.inter hU) inter_subset_right
    have h3 : μ (W ∩ U) ≤ μ W := measure_mono inter_subset_left
    exact absurd (h1.trans (h2.trans h3)) (not_le.2 hμW)
  rw [hνA]
  exact hmain.trans (measure_mono inter_subset_left)
end

section
open Set Function
/-- A continuous bounded function vanishing outside an open set can be cut off with
arbitrarily small error relative to any continuous positive proper weight. -/
theorem exists_smooth_cutoff_weighted_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (g W : E → ℝ) (hg : Continuous g)
    (hW : Continuous W) (hW1 : ∀ x, 1 ≤ W x)
    (hproper : ∀ R : ℝ, IsCompact {x | W x ≤ R})
    (hzero : ∀ x ∉ U, g x = 0) {C ε : ℝ} (hC : ∀ x, |g x| ≤ C) (hε : 0 < ε) :
    ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, |g x - χ x * g x| ≤ ε * W x) := by
  let K : Set E := {x | ε * W x ≤ |g x|}
  have hKclosed : IsClosed K := isClosed_le (continuous_const.mul hW) hg.abs
  have hKcompact : IsCompact K := (hproper (C / ε)).of_isClosed_subset hKclosed
    (fun x hx => (le_div_iff₀ hε).mpr (by
      have hh := (hx).trans (hC x)
      simpa only [mul_comm] using hh))
  have hKU : K ⊆ U := by
    intro x hx
    by_contra hxu
    have hh : ε * W x ≤ 0 := by
      have hk : ε * W x ≤ |g x| := hx
      rw [hzero x hxu, abs_zero] at hk
      exact hk
    have hpos := mul_pos hε (lt_of_lt_of_le zero_lt_one (hW1 x))
    exact (not_le_of_gt hpos) hh
  obtain ⟨χ, hχ, hc, hs, hr, hone⟩ := exists_smooth_bump_of_isCompact_subset_isOpen hKcompact hU hKU
  refine ⟨χ, hχ, hc, hs, hr, fun x => ?_⟩
  by_cases hx : x ∈ K
  · rw [hone x hx, one_mul, sub_self, abs_zero]
    exact mul_nonneg hε.le (zero_le_one.trans (hW1 x))
  · have herr : |g x| ≤ ε * W x := (not_le.mp hx).le
    have hfactor := sub_nonneg.mpr (hr x).2
    calc
      |g x - χ x * g x| = |(1 - χ x) * g x| := by congr 1; ring
      _ = (1 - χ x) * |g x| := by rw [abs_mul, abs_of_nonneg hfactor]
      _ ≤ 1 * |g x| := mul_le_mul_of_nonneg_right
        (by linarith only [(hr x).1]) (abs_nonneg _)
      _ ≤ ε * W x := by simpa only [one_mul] using herr

/-- Accumulate cutoffs using the smooth union operation `a + (1-a)b`. -/
def accumulatedCutoffs {E : Type*} (χ : ℕ → E → ℝ) : ℕ → E → ℝ
  | 0 => χ 0
  | j + 1 => fun x => accumulatedCutoffs χ j x + (1 - accumulatedCutoffs χ j x) * χ (j + 1) x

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
    constructor <;> nlinarith only [ha.1, hprod, hnon]

section
variable {E : Type*}

/-- Accumulated cutoffs increase pointwise. -/
theorem monotone_accumulatedCutoffs (χ : ℕ → E → ℝ)
    (hχ : ∀ j x, 0 ≤ χ j x ∧ χ j x ≤ 1) (x : E) :
    Monotone (fun j => accumulatedCutoffs χ j x) := by
  apply monotone_nat_of_le_succ
  intro j
  exact le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr (accumulatedCutoffs_bounds χ hχ j x).2) (hχ (j + 1) x).1)

/-- The accumulated cutoff at an index dominates that index's input cutoff. -/
theorem le_accumulatedCutoffs (χ : ℕ → E → ℝ)
    (hχ : ∀ j x, 0 ≤ χ j x ∧ χ j x ≤ 1) (j : ℕ) (x : E) :
    χ j x ≤ accumulatedCutoffs χ j x := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    have ha := (accumulatedCutoffs_bounds χ hχ j x).1
    have hp := mul_nonneg ha (sub_nonneg.mpr (hχ (j + 1) x).2)
    dsimp only [accumulatedCutoffs]
    nlinarith only [hp]

/-- Accumulation preserves smoothness, compact support and an interior support condition. -/
theorem accumulatedCutoffs_regular [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (χ : ℕ → E → ℝ)
    (hχ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (χ j) ∧ HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ U) :
    ∀ j, ContDiff ℝ (⊤ : ℕ∞) (accumulatedCutoffs χ j) ∧
      HasCompactSupport (accumulatedCutoffs χ j) ∧ tsupport (accumulatedCutoffs χ j) ⊆ U := by
  intro j
  induction j with
  | zero => exact hχ 0
  | succ j ih =>
    refine ⟨ih.1.add ((contDiff_const.sub ih.1).mul (hχ (j + 1)).1),
      ih.2.1.add (hχ (j + 1)).2.1.mul_left, ?_⟩
    exact (tsupport_add _ _).trans (union_subset ih.2.2
      (tsupport_mul_subset_right.trans (hχ (j + 1)).2.2))

/-- Every open finite-dimensional real set has increasing smooth compact interior cutoffs,
eventually identically one at each of its points. -/
theorem exists_increasing_smooth_interior_cutoffs [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) :
    ∃ χ : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (χ j) ∧ HasCompactSupport (χ j) ∧ tsupport (χ j) ⊆ U) ∧
      (∀ j x, 0 ≤ χ j x ∧ χ j x ≤ 1) ∧ (∀ x, Monotone (fun j => χ j x)) ∧
      ∀ x ∈ U, ∃ N : ℕ, ∀ j, N ≤ j → χ j x = 1 := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have : SigmaCompactSpace U := inferInstance
  let K (j : ℕ) := Subtype.val '' compactCovering U j
  have hK (j : ℕ) :=
    (isCompact_compactCovering U j).image continuous_subtype_val
  have hKU (j : ℕ) : K j ⊆ U := fun x hx => by
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  choose χ hs hc ht hb h1 using
    (fun j => exists_smooth_bump_of_isCompact_subset_isOpen (hK j) hU (hKU j))
  refine ⟨accumulatedCutoffs χ, accumulatedCutoffs_regular χ
    (fun j => ⟨hs j, hc j, ht j⟩), accumulatedCutoffs_bounds χ hb,
    monotone_accumulatedCutoffs χ hb, ?_⟩
  intro x hx
  obtain ⟨N, hN⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
  have hχN := h1 N x ⟨⟨x, hx⟩, hN, rfl⟩
  refine ⟨N, fun j hj => le_antisymm (accumulatedCutoffs_bounds χ hb j x).2 ?_⟩
  calc
    1 = χ N x := hχN.symm
    _ ≤ accumulatedCutoffs χ N x := le_accumulatedCutoffs χ hb N x
    _ ≤ accumulatedCutoffs χ j x := monotone_accumulatedCutoffs χ hb x hj
end

end

section
open Filter MeasureTheory
open scoped Topology
section
variable (j : ℕ)

/-- The integer index of the upper mesh approximation of a terminal time. -/
def terminalTimeMeshIndex (τ : ℝ) : ℤ := Int.ceil (τ * ((j : ℝ) + 1))

/-- The upper mesh approximation, with mesh size `1 / (j + 1)`. -/
def terminalTimeMesh (τ : ℝ) : ℝ :=
  (terminalTimeMeshIndex j τ : ℝ) / ((j : ℝ) + 1)

/-- The mesh index is Borel measurable. -/
theorem measurable_terminalTimeMeshIndex : Measurable (terminalTimeMeshIndex j) :=
  Int.measurable_ceil.comp (measurable_id.mul_const _)

/-- Every upper mesh approximation is at least the original time. -/
theorem le_terminalTimeMesh (τ : ℝ) : τ ≤ terminalTimeMesh j τ := by
  rw [terminalTimeMesh, le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)]
  exact Int.le_ceil _

/-- The upper mesh error is at most the mesh size. -/
theorem terminalTimeMesh_sub_le (τ : ℝ) :
    terminalTimeMesh j τ - τ ≤ 1 / ((j : ℝ) + 1) := by
  have hh := Int.ceil_lt_add_one (τ * ((j : ℝ) + 1))
  dsimp only [terminalTimeMesh, terminalTimeMeshIndex]
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)]
  field_simp
  linarith only [hh]

end

/-- Upper mesh times tend to their original terminal time. -/
theorem tendsto_terminalTimeMesh (τ : ℝ) :
    Tendsto (fun j => terminalTimeMesh j τ) atTop (𝓝 τ) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm (j : ℕ) :=
    Real.norm_of_nonneg (sub_nonneg.mpr (le_terminalTimeMesh j τ))
  simp only [hnorm]
  exact squeeze_zero (fun j => sub_nonneg.mpr (le_terminalTimeMesh j τ))
    (fun j => terminalTimeMesh_sub_le j τ) tendsto_one_div_add_atTop_nhds_zero_nat
end

section
open CompactlySupportedContinuousMap
open scoped CompactlySupported BoundedContinuousFunction
variable {X : Type*} [TopologicalSpace X]

/-- The inclusion of `C_c(X, ℝ)` into bounded continuous functions, as a linear map. -/
def ccToBcfLinear : C_c(X, ℝ) →ₗ[ℝ] (X →ᵇ ℝ) where
  toFun f := f.toBoundedContinuousFunction
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

/-- The sup norm of a compactly supported continuous function, as a seminorm. -/
def ccSupSeminorm : Seminorm ℝ C_c(X, ℝ) :=
  (normSeminorm ℝ (X →ᵇ ℝ)).comp ccToBcfLinear

section
variable (f : C_c(X, ℝ))

/-- A compactly supported function is pointwise bounded by its sup seminorm. -/
theorem abs_apply_le_ccSupSeminorm (x : X) : |f x| ≤ ccSupSeminorm f :=
  BoundedContinuousFunction.norm_coe_le_norm (f.toBoundedContinuousFunction) x

/-- The sup seminorm is nonnegative. -/
theorem ccSupSeminorm_nonneg : 0 ≤ ccSupSeminorm f :=
  norm_nonneg (f.toBoundedContinuousFunction)

end

/-- A uniform bound dominates the sup seminorm. -/
theorem ccSupSeminorm_le {f : C_c(X, ℝ)} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, |f x| ≤ c) :
    ccSupSeminorm f ≤ c :=
  (BoundedContinuousFunction.norm_le hc).2 h

/-- Two functionals bounded by the sup norm and agreeing on a uniformly dense family agree. -/
theorem eq_of_bounded_of_dense {P : Type*} (T : P → C_c(X, ℝ))
    (ℓ₁ ℓ₂ : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (h₁ : ∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) → |ℓ₁ f| ≤ c)
    (h₂ : ∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) → |ℓ₂ f| ≤ c)
    (hagree : ∀ F, ℓ₁ (T F) = ℓ₂ (T F))
    (hdense : ∀ f : C_c(X, ℝ), ∀ ε : ℝ, 0 < ε → ∃ F, ∀ x, |T F x - f x| ≤ ε) :
    ℓ₁ = ℓ₂ := by
  refine LinearMap.ext fun f => ?_
  have key : ∀ ε : ℝ, 0 < ε → |ℓ₁ f - ℓ₂ f| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨F, hF⟩ := hdense f ε hε
    have e₁ := h₁ (f - T F) ε hε.le (fun x => by
      rw [CompactlySupportedContinuousMap.sub_apply, abs_sub_comm]; exact hF x)
    have e₂ := h₂ (f - T F) ε hε.le (fun x => by
      rw [CompactlySupportedContinuousMap.sub_apply, abs_sub_comm]; exact hF x)
    have hsub : ℓ₁ f - ℓ₂ f = ℓ₁ (f - T F) - ℓ₂ (f - T F) := by
      rw [map_sub, map_sub, hagree F]; ring
    rw [hsub]
    calc |ℓ₁ (f - T F) - ℓ₂ (f - T F)| ≤ |ℓ₁ (f - T F)| + |ℓ₂ (f - T F)| := abs_sub _ _
      _ ≤ 2 * ε := by linarith
  have : |ℓ₁ f - ℓ₂ f| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / 2) (half_pos hε)
    linarith
  have h0 := abs_nonpos_iff.mp this
  linarith

/-- Positive extension from a dense probe family closed under squaring. -/
theorem exists_positive_extension_of_dense {P : Type*} [AddCommGroup P] [Module ℝ P]
    (T : P →ₗ[ℝ] C_c(X, ℝ)) (s : P →ₗ[ℝ] ℝ)
    (hbd : ∀ F c, 0 ≤ c → (∀ x, |T F x| ≤ c) → |s F| ≤ c)
    (hpos : ∀ F, (∀ x, 0 ≤ T F x) → 0 ≤ s F)
    (hsq : ∀ F, ∃ G, T G = T F * T F)
    (hdense : ∀ f : C_c(X, ℝ), ∀ ε : ℝ, 0 < ε → ∃ F, ∀ x, |T F x - f x| ≤ ε) :
    ∃ ℓ : C_c(X, ℝ) →ₚ[ℝ] ℝ,
      (∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) → |ℓ f| ≤ c) ∧ ∀ F, ℓ (T F) = s F := by
  have hker : LinearMap.ker T ≤ LinearMap.ker s := by
    intro F hF
    have hT : T F = 0 := hF
    have := hbd F 0 le_rfl (fun x => by simp [hT])
    exact abs_nonpos_iff.mp this
  let ℓ₀ : LinearMap.range T →ₗ[ℝ] ℝ :=
    ((LinearMap.ker T).liftQ s hker).comp T.quotKerEquivRange.symm.toLinearMap
  have hℓ₀ : ∀ F, ℓ₀ ⟨T F, LinearMap.mem_range_self T F⟩ = s F := by
    intro F
    simp only [ℓ₀, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image T F]
    rfl
  have hp : ∀ d : LinearMap.range T, ℓ₀ d ≤ ccSupSeminorm (d : C_c(X, ℝ)) := by
    rintro ⟨_, F, rfl⟩
    rw [hℓ₀ F]
    exact (le_abs_self _).trans
      (hbd F _ (ccSupSeminorm_nonneg _) (fun x => abs_apply_le_ccSupSeminorm _ x))
  obtain ⟨g, hg, hgp⟩ := Module.Dual.exists_extension_of_le_seminorm_real
    (LinearMap.range T) ℓ₀ hp
  have hgT : ∀ F, g (T F) = s F := fun F => by
    rw [← hℓ₀ F]; exact hg ⟨T F, LinearMap.mem_range_self T F⟩
  have hgbd : ∀ f c, 0 ≤ c → (∀ x, |f x| ≤ c) → |g f| ≤ c := fun f c hc h =>
    (hgp f).trans (ccSupSeminorm_le hc h)
  have hgpos : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ g f := by
    intro f hf
    let k := f.compLeft ⟨Real.sqrt, Real.continuous_sqrt⟩
    have hk : ∀ x, k x = Real.sqrt (f x) := fun x =>
      compLeft_apply (g := ⟨Real.sqrt, Real.continuous_sqrt⟩) (by simp) f x
    have hkk : ∀ x, k x * k x = f x := fun x => by
      rw [hk]; exact Real.mul_self_sqrt (hf x)
    set M : ℝ := ccSupSeminorm k with hM
    have hM0 : 0 ≤ M := ccSupSeminorm_nonneg _
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ : ℝ := min 1 (ε / (2 * M + 1)) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδε : δ * (2 * M + 1) ≤ ε := by
      have : δ ≤ ε / (2 * M + 1) := min_le_right _ _
      calc δ * (2 * M + 1) ≤ ε / (2 * M + 1) * (2 * M + 1) :=
            mul_le_mul_of_nonneg_right this (by linarith)
        _ = ε := by field_simp
    obtain ⟨F, hF⟩ := hdense k δ hδ0
    obtain ⟨G, hG⟩ := hsq F
    have hGx : ∀ x, T G x = T F x * T F x := fun x => by rw [hG]; rfl
    have hbound : ∀ x, |f x - T G x| ≤ δ * (2 * M + 1) := by
      intro x
      have h1 := hF x
      have h2 := abs_apply_le_ccSupSeminorm k x
      have h3 : |T F x + k x| ≤ 2 * M + 1 := by
        have : T F x + k x = (T F x - k x) + 2 * k x := by ring
        rw [this]
        calc |(T F x - k x) + 2 * k x| ≤ |T F x - k x| + |2 * k x| := abs_add_le _ _
          _ ≤ 2 * M + 1 := by
            rw [abs_mul]; norm_num; linarith
      have h4 : f x - T G x = (k x - T F x) * (k x + T F x) := by
        rw [hGx, ← hkk x]; ring
      rw [h4, abs_mul, abs_sub_comm, add_comm]
      exact mul_le_mul h1 h3 (abs_nonneg _) hδ0.le
    have hgGp : 0 ≤ g (T G) := by
      rw [hgT]; exact hpos G (fun x => by rw [hGx]; exact mul_self_nonneg _)
    have hrest' : |g (f - T G)| ≤ ε :=
      (hgbd (f - T G) (δ * (2 * M + 1)) (by positivity) (fun x => by
        rw [CompactlySupportedContinuousMap.sub_apply]; exact hbound x)).trans hδε
    have hsplit : g f = g (T G) + g (f - T G) := by rw [← map_add]; congr 1; abel
    have hneg := (neg_le_neg hrest').trans (neg_abs_le _)
    linarith
  have hnn : ∀ f : C_c(X, ℝ), 0 ≤ f → 0 ≤ g f := fun f hf =>
    hgpos f (fun x => by simpa using (CompactlySupportedContinuousMap.le_def.1 hf) x)
  exact ⟨PositiveLinearMap.mk₀ g hnn, hgbd, hgT⟩
end

section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped CompactlySupported ENNReal NNReal
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- A sequence of compactly supported cutoffs with values in `[0, 1]` tending to `1`. -/
theorem exists_compactSupport_cutoff :
    ∃ φ : ℕ → C_c(X, ℝ), (∀ j x, 0 ≤ φ j x ∧ φ j x ≤ 1) ∧
      ∀ x, Tendsto (fun j => φ j x) atTop (𝓝 1) := by
  let K := CompactExhaustion.choice X
  have hex : ∀ j, ∃ f : C(X, ℝ), EqOn f 1 (K j) ∧ IsCompact (tsupport f) ∧
      tsupport f ⊆ interior (K (j + 1)) ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := fun j =>
    exists_continuousMap_one_of_isCompact_subset_isOpen (K.isCompact j) isOpen_interior
      (K.subset_interior_succ j)
  choose f hf1 hfc hfs hf01 using hex
  refine ⟨fun j => ⟨f j, hfc j⟩, fun j x => hf01 j x, fun x => ?_⟩
  obtain ⟨J, hJ⟩ : ∃ J, x ∈ K J := by
    have : x ∈ ⋃ J, K J := by rw [K.iUnion_eq]; trivial
    simpa using this
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop J] with j hj
  exact (hf1 j (K.subset hj hJ)).symm

variable {α : Type*} [MeasurableSpace α]

/-- Passing from `C_c` to bounded continuous functions: measurability of the integrals. -/
theorem measurable_integral_of_continuous_bounded (ν : α → Measure X)
    [∀ a, IsFiniteMeasure (ν a)]
    (H : ∀ f : C_c(X, ℝ), Measurable fun a => ∫ x, f x ∂ν a)
    (h : X → ℝ) (hc : Continuous h) (M : ℝ) (hM : ∀ x, |h x| ≤ M) :
    Measurable fun a => ∫ x, h x ∂ν a := by
  obtain ⟨φ, hφ01, hφlim⟩ := exists_compactSupport_cutoff (X := X)
  let g : ℕ → C_c(X, ℝ) := fun j =>
    ⟨⟨fun x => h x * φ j x, hc.mul (φ j).continuous⟩, (φ j).hasCompactSupport.mul_left⟩
  refine measurable_of_tendsto_metrizable (f := fun j a => ∫ x, g j x ∂ν a) (fun j => H (g j))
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

/-- Measurability of the measures of closed sets. -/
theorem measurable_measure_closed [PseudoMetrizableSpace X] (ν : α → Measure X)
    [∀ a, IsFiniteMeasure (ν a)]
    (H : ∀ f : C_c(X, ℝ), Measurable fun a => ∫ x, f x ∂ν a)
    {C : Set X} (hC : IsClosed C) : Measurable fun a => ν a C := by
  have hlim : ∀ a, Tendsto (fun n => ∫⁻ x, (hC.apprSeq n x : ℝ≥0∞) ∂ν a) atTop (𝓝 (ν a C)) :=
    fun a => HasOuterApproxClosed.tendsto_lintegral_apprSeq hC (ν a)
  refine measurable_of_tendsto_metrizable (f := fun n a => ∫⁻ x, (hC.apprSeq n x : ℝ≥0∞) ∂ν a)
    (fun n => ?_) (tendsto_pi_nhds.2 hlim)
  have hcont : Continuous fun x => ((hC.apprSeq n x : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (hC.apprSeq n).continuous
  have hint := measurable_integral_of_continuous_bounded ν H _ hcont 1 fun x => by
    rw [NNReal.abs_eq]; exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hC n x
  have heq : ∀ a, ∫⁻ x, (hC.apprSeq n x : ℝ≥0∞) ∂ν a =
      ENNReal.ofReal (∫ x, ((hC.apprSeq n x : ℝ≥0) : ℝ) ∂ν a) := by
    intro a
    rw [ofReal_integral_eq_lintegral_ofReal]
    · simp
    · exact (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, NNReal.abs_eq]
          exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hC n x)
    · exact Filter.Eventually.of_forall fun x => NNReal.coe_nonneg _
  simp_rw [heq]
  exact hint.ennreal_ofReal

/-- A subprobability-kernel-shaped family is measurable once all `C_c` integrals are. -/
theorem measurable_of_integral_measurable [PseudoMetrizableSpace X] (ν : α → Measure X)
    [∀ a, IsFiniteMeasure (ν a)]
    (H : ∀ f : C_c(X, ℝ), Measurable fun a => ∫ x, f x ∂ν a) : Measurable ν := by
  refine Measurable.measure_of_isPiSystem (S := {s : Set X | IsClosed s}) ?_ isPiSystem_isClosed
    (fun s hs => measurable_measure_closed ν H hs) (measurable_measure_closed ν H isClosed_univ)
  rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]

/-- Passing from a uniformly dense family to all of `C_c`: measurability of the integrals. -/
theorem measurable_integral_of_dense {P : Type*} (T : P → C_c(X, ℝ)) (ν : α → Measure X)
    [∀ a, IsFiniteMeasure (ν a)] (hmass : ∀ a, ν a univ ≤ 1)
    (hdense : ∀ f : C_c(X, ℝ), ∀ ε : ℝ, 0 < ε → ∃ F, ∀ x, |T F x - f x| ≤ ε)
    (hT : ∀ F, Measurable fun a => ∫ x, T F x ∂ν a) (f : C_c(X, ℝ)) :
    Measurable fun a => ∫ x, f x ∂ν a := by
  choose F hF using fun k : ℕ => hdense f (1 / ((k : ℝ) + 1)) (by positivity)
  refine measurable_of_tendsto_metrizable (f := fun k a => ∫ x, T (F k) x ∂ν a) (fun k => hT _)
    (tendsto_pi_nhds.2 fun a => ?_)
  have hbd : ∀ k, |∫ x, T (F k) x ∂ν a - ∫ x, f x ∂ν a| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    rw [← integral_sub (T (F k)).integrable f.integrable]
    have := norm_integral_le_of_norm_le_const (μ := ν a)
      (f := fun x => T (F k) x - f x) (C := 1 / ((k : ℝ) + 1))
      (Filter.Eventually.of_forall fun x => by simpa using hF k x)
    have hreal : (ν a).real univ ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass a)
    calc |∫ x, (T (F k) x - f x) ∂ν a| = ‖∫ x, (T (F k) x - f x) ∂ν a‖ := (Real.norm_eq_abs _).symm
      _ ≤ 1 / ((k : ℝ) + 1) * (ν a).real univ := this
      _ ≤ 1 / ((k : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = 1 / ((k : ℝ) + 1) := mul_one _
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Real.dist_eq]
  exact hbd k
end

section
open Filter Topology
/-- A bounded sequence in a separable real Hilbert space has a weakly convergent
subsequence. -/
theorem exists_hilbert_weak_subsequence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (v : ℕ → H) (R : ℝ) (hv : ∀ j, ‖v j‖ ≤ R) :
    ∃ (u : H) (ν : ℕ → ℕ), StrictMono ν ∧
      ∀ w : H, Tendsto (fun j => inner ℝ (v (ν j)) w)
        atTop (nhds (inner ℝ u w)) := by
  let f : ℕ → WeakDual ℝ H := fun j =>
    StrongDual.toWeakDual ((InnerProductSpace.toDual ℝ H) (v j))
  have hf : ∀ j, f j ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R := by
    intro j
    change dist ((InnerProductSpace.toDual ℝ H) (v j)) 0 ≤ R
    simpa only [dist_zero_right, LinearIsometryEquiv.norm_map] using hv j
  obtain ⟨g, _, ν, hν, hg⟩ := (WeakDual.isSeqCompact_closedBall
    (𝕜 := ℝ) (E := H) 0 R) hf
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual g), ν, hν, ?_⟩
  intro w
  have hw := (WeakDual.eval_continuous w).continuousAt.tendsto.comp hg
  simpa using! hw
end

end HypoellipticAleksandrov.KineticAleksandrov
