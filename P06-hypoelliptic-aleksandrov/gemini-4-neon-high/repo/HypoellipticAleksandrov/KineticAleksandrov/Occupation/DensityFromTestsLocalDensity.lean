module

public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.WholeSpaceAbsorption
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import PDEFoundation.Measure.OneDimensionalCoordinate
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation
open PDE
open MeasureTheory
open scoped ENNReal

section
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The sum of two measures finite on compacts is finite on compacts. -/
theorem finiteOnCompacts_add (ν μ : Measure E) [IsFiniteMeasureOnCompacts ν]
    [IsFiniteMeasureOnCompacts μ] : IsFiniteMeasureOnCompacts (ν + μ) := by
  constructor
  intro K hK
  rw [Measure.add_apply]
  exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩

/-- Compact measurable tests inherit the sharp norm bound from positive smooth tests. -/
theorem abs_integral_le_of_smooth_tests_compact (ν μ : Measure E)
    [ν.IsAddHaarMeasure] [IsFiniteMeasure μ] {U : Set E} (hU : IsOpen U)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ U → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ C * (eLpNorm f p (ν.restrict U)).toReal)
    {f : E → ℝ} (hfp : MemLp f p (ν + μ)) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) (hfK : Function.support f ⊆ K) :
    |∫ x, f x ∂μ| ≤ C * (eLpNorm f p (ν.restrict U)).toReal := by
  have : IsFiniteMeasureOnCompacts (ν + μ) := finiteOnCompacts_add ν μ
  let ε : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hεpos (n : ℕ) : ε n ≠ 0 := by
    dsimp [ε]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hex (n : ℕ) := exists_continuous_test_approximation (ν + μ) hpt hfp
    hK hU hKU hfK (hεpos n)
  choose g hgc hgcompact hgU hgn using hex
  have hμsum : μ ≤ ν + μ := Measure.le_add_left le_rfl
  have hνsum : ν.restrict U ≤ ν + μ := Measure.restrict_le_self.trans (Measure.le_add_right le_rfl)
  have herrμ : Tendsto (fun n => eLpNorm (g n - f) p μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hεlim
      (Eventually.of_forall fun _ => bot_le) ?_
    exact Eventually.of_forall fun n =>
      (eLpNorm_mono_measure _ hμsum).trans (hgn n)
  have herrν : Tendsto (fun n => eLpNorm (g n - f) p (ν.restrict U))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hεlim
      (Eventually.of_forall fun _ => bot_le) ?_
    exact Eventually.of_forall fun n =>
      (eLpNorm_mono_measure _ hνsum).trans (hgn n)
  have hLpμ : MemLp f p μ := hfp.mono_measure hμsum
  have hL1 := tendsto_eLpNorm_one_of_finite μ hp
    (fun n => (hgc n).aestronglyMeasurable.sub hLpμ.aestronglyMeasurable) herrμ
  have hi :=
    tendsto_integral_of_L1' f
      (Eventually.of_forall fun n => (hgc n).integrable_of_hasCompactSupport
        (hgcompact n)) hL1
  have hLpν : MemLp f p (ν.restrict U) := hfp.mono_measure hνsum
  have hn := tendsto_eLpNorm_of_tendsto_sub hp
    (fun n => (hgc n).aestronglyMeasurable) hLpν.aestronglyMeasurable
    hLpν.eLpNorm_ne_top herrν
  have hnr :=
    (ENNReal.continuousAt_toReal hLpν.eLpNorm_ne_top).tendsto.comp hn
  exact le_of_tendsto_of_tendsto' hi.abs (tendsto_const_nhds.mul hnr)
    (fun n => abs_integral_le_of_smooth_tests ν μ hU hp hpt hC htest
      (hgc n) (hgcompact n) (hgU n))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Bounded measurable functions supported on a compact set belong to every finite `Lp`. -/
theorem memLp_of_bounded_compact_support (η : Measure E) [IsFiniteMeasureOnCompacts η]
    {f : E → ℝ} (hf : Measurable f) {K : Set E} (hK : IsCompact K)
    (hfK : Function.support f ⊆ K) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (p : ℝ≥0∞) : MemLp f p η := by
  have : IsFiniteMeasure (η.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  have hfp : MemLp f p (η.restrict K) :=
    MemLp.of_bound hf.aestronglyMeasurable M
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hM x)
  have heq : K.indicator f = f := by
    ext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx]
      exact (Function.notMem_support.mp (fun h => hx (hfK h))).symm
  rw [← heq]
  exact (memLp_indicator_iff_restrict hK.measurableSet).2 hfp
end

section
open Set Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Smooth-test norm bounds force absolute continuity with respect to restricted Haar measure. -/
theorem absolutelyContinuous_of_smooth_tests (ν μ : Measure E)
    [ν.IsAddHaarMeasure] [IsFiniteMeasure μ] {U : Set E} (hU : IsOpen U)
    (hμU : μ Uᶜ = 0) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ U → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ C * (eLpNorm f p (ν.restrict U)).toReal) :
    μ ≪ ν.restrict U := by
  have : IsFiniteMeasureOnCompacts (ν + μ) := finiteOnCompacts_add ν μ
  have hcompact : ∀ K : Set E, IsCompact K → K ⊆ U → ν K = 0 → μ K = 0 := by
    intro K hK hKU hνK
    let f : E → ℝ := K.indicator (fun _ => 1)
    have hf : Measurable f := measurable_const.indicator hK.measurableSet
    have hsupport : Function.support f ⊆ K := Set.support_indicator_subset
    have hb : ∀ x, |f x| ≤ 1 := by
      intro x
      by_cases hx : x ∈ K <;> simp [f, hx]
    have hfp := memLp_of_bounded_compact_support (ν + μ) hf hK hsupport hb p
    have hn : eLpNorm f p (ν.restrict U) = 0 := by
      have hnull : (ν.restrict U) K = 0 := by
        rw [Measure.restrict_apply hK.measurableSet]
        exact measure_mono_null inter_subset_left hνK
      rw [eLpNorm_congr_ae (show f =ᵐ[ν.restrict U] 0 from ?_)]
      · simp
      · have hx0 : ∀ᵐ x ∂ν.restrict U, x ∉ K := by
          rw [ae_iff]
          simpa using hnull
        filter_upwards [hx0] with x hx
        simp [f, hx]
    have hi := abs_integral_le_of_smooth_tests_compact ν μ hU hp hpt hC htest
      hfp hK hKU hsupport
    rw [hn, ENNReal.toReal_zero, mul_zero] at hi
    have hreal : (μ K).toReal = 0 := by
      simpa [f, integral_indicator hK.measurableSet, measureReal_def] using
        le_antisymm hi (abs_nonneg _)
    exact ((ENNReal.toReal_eq_zero_iff (μ K)).mp hreal).resolve_right
      (measure_ne_top μ K)
  intro A hA
  let A' := toMeasurable (ν.restrict U) A
  have hA' : MeasurableSet A' := measurableSet_toMeasurable _ _
  have hνA' : ν (A' ∩ U) = 0 := by
    rwa [← Measure.restrict_apply hA', measure_toMeasurable]
  have hμA' : μ (A' ∩ U) = 0 := by
    rw [(hA'.inter hU.measurableSet).measure_eq_iSup_isCompact μ]
    apply le_antisymm _ (bot_le)
    refine iSup_le fun K => iSup_le fun hKsub => iSup_le fun hK => ?_
    exact (hcompact K hK (hKsub.trans inter_subset_right)
      (measure_mono_null hKsub hνA')).le
  have hμA0 : μ A' = 0 := by
    rwa [measure_inter_conull hμU] at hμA'
  exact measure_mono_null (subset_toMeasurable _ _) hμA0
end

section
open Filter
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}

/-- Unit `L¹` and `Lʳ` bounds imply a uniform bound at every intervening exponent. -/
theorem memLp_intermediate_of_unit_bounds {r γ : ℝ} (hr : 1 < r)
    (hγ : 1 ≤ γ) (hγr : γ ≤ r) (h1 : MemLp g 1 μ)
    (hrLp : MemLp g (ENNReal.ofReal r) μ)
    (h1n : (eLpNorm g 1 μ).toReal ≤ 1)
    (hrn : (eLpNorm g (ENNReal.ofReal r) μ).toReal ≤ 1) :
    MemLp g (ENNReal.ofReal γ) μ ∧
      (eLpNorm g (ENNReal.ofReal γ) μ).toReal ≤ 2 := by
  have hγpos : 0 < γ := zero_lt_one.trans_le hγ
  have hrpos := zero_lt_one.trans hr
  have hgr : Integrable (fun x => ‖g x‖ ^ r) μ := by
    simpa only [ENNReal.toReal_ofReal hrpos.le] using
      (memLp_one_iff_integrable.1 (hrLp.norm_rpow
        (ne_of_gt (ENNReal.ofReal_pos.2 hrpos)) ENNReal.ofReal_ne_top))
  have hg1 := (memLp_one_iff_integrable.1 h1).norm
  have hpoint (x : α) : ‖g x‖ ^ γ ≤ ‖g x‖ + ‖g x‖ ^ r := by
    by_cases hx : ‖g x‖ ≤ 1
    · exact (Real.rpow_le_self_of_le_one (norm_nonneg _) hx hγ).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hγr).trans
        (le_add_of_nonneg_left (norm_nonneg _))
  have hpowmeas :=
    (Real.continuous_rpow_const hγpos.le).comp_aestronglyMeasurable h1.aestronglyMeasurable.norm
  have hgγ : Integrable (fun x => ‖g x‖ ^ γ) μ :=
    (hg1.add hgr).mono' hpowmeas (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hpoint x)
  have hγLp : MemLp g (ENNReal.ofReal γ) μ := by
    apply (integrable_norm_rpow_iff h1.aestronglyMeasurable
      (ne_of_gt (ENNReal.ofReal_pos.2 hγpos)) ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal hγpos.le] using hgγ
  have hint : (∫ x, ‖g x‖ ^ γ ∂μ) ≤ 2 := by
    calc
      _ ≤ ∫ x, ‖g x‖ + ‖g x‖ ^ r ∂μ := integral_mono hgγ (hg1.add hgr) hpoint
      _ = (eLpNorm g 1 μ).toReal +
          (eLpNorm g (ENNReal.ofReal r) μ).toReal ^ r := by
        rw [integral_add hg1 hgr,
          ← toReal_eLpNorm_ofReal_rpow_eq_integral_rpow_norm hrpos hrLp]
        have heq := toReal_eLpNorm_ofReal_rpow_eq_integral_rpow_norm
          (p := 1) zero_lt_one (by simpa using h1)
        simpa using congrArg (fun a => a + (eLpNorm g (ENNReal.ofReal r) μ).toReal ^ r)
          heq.symm
      _ ≤ 2 := by
        have hb : (eLpNorm g (ENNReal.ofReal r) μ).toReal ^ r ≤ 1 := by
          simpa only [Real.one_rpow] using Real.rpow_le_rpow ENNReal.toReal_nonneg hrn hrpos.le
        linarith
  refine ⟨hγLp, ?_⟩
  have hp := toReal_eLpNorm_ofReal_rpow_eq_integral_rpow_norm hγpos hγLp
  have htwo : (2 : ℝ) ≤ 2 ^ γ := Real.self_le_rpow_of_one_le (by norm_num) hγ
  have hn : (eLpNorm g (ENNReal.ofReal γ) μ).toReal ^ γ ≤ 2 ^ γ := by
    rw [hp]
    exact hint.trans htwo
  exact (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (by norm_num) hγpos).mp hn

/-- Multiplication by a scalar scales the real `Lp` norm by its absolute value. -/
theorem toReal_eLpNorm_const_mul (c : ℝ) (f : α → ℝ) (p : ℝ≥0∞) (μ : Measure α) :
    (eLpNorm (fun x => c * f x) p μ).toReal = |c| * (eLpNorm f p μ).toReal := by
  change (eLpNorm (c • f) p μ).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs]

/-- Two endpoint bounds of size `A` give an intermediate bound of size `2A`, even
when the reference measure has infinite mass. -/
theorem memLp_intermediate_of_bounds {r γ A : ℝ} (hr : 1 < r)
    (hγ : 1 ≤ γ) (hγr : γ ≤ r) (hA : 0 ≤ A) (h1 : MemLp g 1 μ)
    (hrLp : MemLp g (ENNReal.ofReal r) μ)
    (h1n : (eLpNorm g 1 μ).toReal ≤ A)
    (hrn : (eLpNorm g (ENNReal.ofReal r) μ).toReal ≤ A) :
    MemLp g (ENNReal.ofReal γ) μ ∧
      (eLpNorm g (ENNReal.ofReal γ) μ).toReal ≤ 2 * A := by
  rcases hA.eq_or_lt with hAz | hAp
  · have hzero : eLpNorm g 1 μ = 0 := by
      apply (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm
        (h1n.trans (by rw [← hAz])) ENNReal.toReal_nonneg) |>.resolve_right
        h1.eLpNorm_ne_top
    have hae := (eLpNorm_eq_zero_iff one_ne_zero).mp hzero
    have hn : eLpNorm g (ENNReal.ofReal γ) μ = 0 := by
      rw [eLpNorm_congr_ae hae]
      simp
    refine ⟨by rw [memLp_iff, hn]; exact ENNReal.zero_lt_top, ?_⟩
    rw [hn, ENNReal.toReal_zero, ← hAz, mul_zero]
  · let f : α → ℝ := fun x => A⁻¹ * g x
    have hf1 : MemLp f 1 μ := h1.const_mul _
    have hfr : MemLp f (ENNReal.ofReal r) μ := hrLp.const_mul _
    have hfn (p : ℝ≥0∞) (hn : (eLpNorm g p μ).toReal ≤ A) :
        (eLpNorm f p μ).toReal ≤ 1 := by
      rw [toReal_eLpNorm_const_mul, abs_of_pos (inv_pos.mpr hAp)]
      exact (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hAp.le)).trans_eq
        (inv_mul_cancel₀ hAp.ne')
    obtain ⟨hfγ, hfγn⟩ := memLp_intermediate_of_unit_bounds hr hγ hγr hf1 hfr
      (hfn 1 h1n) (hfn _ hrn)
    have heq : (fun x => A * f x) = g := by
      funext x
      simp only [f, ← mul_assoc, mul_inv_cancel₀ hAp.ne', one_mul]
    have hγLp : MemLp g (ENNReal.ofReal γ) μ := heq ▸ hfγ.const_mul A
    refine ⟨hγLp, ?_⟩
    rw [← heq, toReal_eLpNorm_const_mul, abs_of_pos hAp]
    exact (mul_le_mul_of_nonneg_left hfγn hAp.le).trans_eq (mul_comm A 2)
end

section
open Set
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The absolute value of `g`, truncated to the set where it is at most
`n + 1`. -/
def truncatedAbs (g : α → ℝ) (n : ℕ) (x : α) : ℝ :=
  {x | |g x| ≤ n + 1}.indicator (fun x => |g x|) x

/-- The signed conjugate power of the bounded absolute-value truncation. -/
def signedTruncatedDualPower (g : α → ℝ) (r : ℝ) (n : ℕ) (x : α) : ℝ :=
  if 0 ≤ g x then (truncatedAbs g n x) ^ (r - 1)
  else -(truncatedAbs g n x) ^ (r - 1)

/-- The absolute-value truncation is measurable. -/
theorem measurable_truncatedAbs {g : α → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (truncatedAbs g n) := by
  exact hg.norm.indicator (measurableSet_le hg.norm measurable_const)

omit [MeasurableSpace α] in
/-- The absolute-value truncation is nonnegative. -/
theorem truncatedAbs_nonneg (g : α → ℝ) (n : ℕ) (x : α) :
    0 ≤ truncatedAbs g n x := by
  by_cases hx : x ∈ {x | |g x| ≤ n + 1}
  · rw [truncatedAbs, indicator_of_mem hx]
    exact abs_nonneg _
  · rw [truncatedAbs, indicator_of_notMem hx]

omit [MeasurableSpace α] in
/-- The truncation is bounded by its cutoff. -/
theorem abs_truncatedAbs_le (g : α → ℝ) (n : ℕ) (x : α) :
    |truncatedAbs g n x| ≤ n + 1 := by
  by_cases hx : x ∈ {x | |g x| ≤ n + 1}
  · rw [truncatedAbs, indicator_of_mem hx, abs_abs]
    exact hx
  · rw [truncatedAbs, indicator_of_notMem hx, abs_zero]
    positivity

/-- Bounded truncations belong to every Lp space over a finite measure. -/
theorem memLp_truncatedAbs [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : Measurable g) (n : ℕ) (p : ENNReal) :
    MemLp (truncatedAbs g n) p μ := by
  apply MemLp.of_bound (measurable_truncatedAbs hg n).aestronglyMeasurable (n + 1)
  exact ae_of_all _ fun x => by
    simpa using abs_truncatedAbs_le g n x

/-- The signed truncated dual power is measurable and globally bounded. -/
theorem signedTruncatedDualPower_measurable_bounded
    {g : α → ℝ} (hg : Measurable g) {r : ℝ} (hr : 1 < r) (n : ℕ) :
    Measurable (signedTruncatedDualPower g r n) ∧
      ∀ x, |signedTruncatedDualPower g r n x| ≤
        (n + 1 : ℝ) ^ (r - 1) := by
  have hpow :=
    (Real.continuous_rpow_const (sub_nonneg.mpr hr.le)).measurable.comp
      (measurable_truncatedAbs hg n)
  refine ⟨Measurable.ite (measurableSet_le measurable_const hg) hpow hpow.neg,
    fun x => ?_⟩
  rw [signedTruncatedDualPower]
  by_cases hx : 0 ≤ g x
  · rw [ite_eq_left hx, abs_of_nonneg (Real.rpow_nonneg (truncatedAbs_nonneg g n x) _)]
    have hbound := abs_truncatedAbs_le g n x
    rw [abs_of_nonneg (truncatedAbs_nonneg g n x)] at hbound
    exact Real.rpow_le_rpow (truncatedAbs_nonneg g n x)
      hbound
      (sub_nonneg.mpr hr.le)
  · rw [ite_eq_right hx, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (truncatedAbs_nonneg g n x) _)]
    have hbound := abs_truncatedAbs_le g n x
    rw [abs_of_nonneg (truncatedAbs_nonneg g n x)] at hbound
    exact Real.rpow_le_rpow (truncatedAbs_nonneg g n x)
      hbound (sub_nonneg.mpr hr.le)

/-- The signed test has the same conjugate norm as the unsigned dual power. -/
theorem eLpNorm_signedTruncatedDualPower
    {g : α → ℝ} (hg : Measurable g) {r : ℝ} (hr : 1 < r) (n : ℕ) :
    eLpNorm (signedTruncatedDualPower g r n)
        (ENNReal.ofReal (r / (r - 1))) μ =
      eLpNorm (truncatedAbs g n) (ENNReal.ofReal r) μ ^ (r - 1) := by
  have hTrunc := measurable_truncatedAbs hg n
  rw [eLpNorm_congr_norm_ae
    (signedTruncatedDualPower_measurable_bounded hg hr n).1.aestronglyMeasurable
    ((hTrunc.pow_const (r - 1)).aestronglyMeasurable)
    (ae_of_all _ fun x => by
      show ‖signedTruncatedDualPower g r n x‖ =
        ‖(truncatedAbs g n x) ^ (r - 1)‖
      rw [signedTruncatedDualPower]
      split_ifs <;> simp)]
  have hrSub := sub_pos.mpr hr
  have hexp : ENNReal.ofReal (r / (r - 1)) * ENNReal.ofReal (r - 1) =
      ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul (div_nonneg (zero_le_one.trans hr.le) hrSub.le)]
    congr 1
    field_simp
  have hfun : (fun x => truncatedAbs g n x ^ (r - 1)) =
      fun x => ‖truncatedAbs g n x‖ ^ (r - 1) := by
    funext x
    rw [Real.norm_of_nonneg (truncatedAbs_nonneg g n x)]
  rw [hfun, eLpNorm_norm_rpow _ hTrunc.aestronglyMeasurable hrSub, hexp]

omit [MeasurableSpace α] in
private theorem signedTruncatedDualPower_mul
    (g : α → ℝ) {r : ℝ} (hr : 1 < r) (n : ℕ) (x : α) :
    signedTruncatedDualPower g r n x * g x =
      truncatedAbs g n x ^ r := by
  by_cases hxmem : x ∈ {x | |g x| ≤ n + 1}
  · rw [truncatedAbs, indicator_of_mem hxmem]
    by_cases hxzero : |g x| = 0
    · have hgzero : g x = 0 := abs_eq_zero.mp hxzero
      rw [signedTruncatedDualPower, truncatedAbs, indicator_of_mem hxmem, hgzero,
        abs_zero, Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hr)),
        Real.zero_rpow (ne_of_gt (zero_lt_one.trans hr))]
      simp
    · have habsPos : 0 < |g x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hxzero)
      by_cases hx : 0 ≤ g x
      · rw [signedTruncatedDualPower, ite_eq_left hx, truncatedAbs,
          indicator_of_mem hxmem, abs_of_nonneg hx]
        calc
          g x ^ (r - 1) * g x = g x ^ (r - 1) * g x ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = g x ^ ((r - 1) + 1) := (Real.rpow_add (by simpa [abs_of_nonneg hx]
            using habsPos) _ _).symm
          _ = g x ^ r := by
            congr 1
            ring
      · have hxneg : g x < 0 := lt_of_not_ge hx
        rw [signedTruncatedDualPower, ite_eq_right hx, truncatedAbs,
          indicator_of_mem hxmem, abs_of_neg hxneg]
        calc
          -(-g x) ^ (r - 1) * g x = (-g x) ^ (r - 1) * (-g x) := by ring
          _ =
              (-g x) ^ (r - 1) * (-g x) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (-g x) ^ ((r - 1) + 1) :=
            (Real.rpow_add (by linarith) _ _).symm
          _ = (-g x) ^ r := by
            congr 1
            ring
  · rw [signedTruncatedDualPower, truncatedAbs, indicator_of_notMem hxmem]
    rw [Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hr)),
      Real.zero_rpow (ne_of_gt (zero_lt_one.trans hr))]
    simp

/-- Pairing the signed test with `g` gives exactly the `r`th moment, hence the
`r`th power of the real `Lʳ` norm of the truncation. -/
theorem integral_signedTruncatedDualPower_mul
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Measurable g)
    {r : ℝ} (hr : 1 < r) (n : ℕ) :
    ∫ x, signedTruncatedDualPower g r n x * g x ∂μ =
      (eLpNorm (truncatedAbs g n) (ENNReal.ofReal r) μ).toReal ^ r := by
  rw [toReal_eLpNorm_ofReal_rpow_eq_integral_rpow_norm
    (zero_lt_one.trans hr) (memLp_truncatedAbs hg n _)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change signedTruncatedDualPower g r n x * g x = ‖truncatedAbs g n x‖ ^ r
    rw [signedTruncatedDualPower_mul g hr n x, Real.norm_eq_abs,
      abs_of_nonneg (truncatedAbs_nonneg g n x)]

end

section
open Filter
open scoped Topology
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A sharp bound against every bounded measurable conjugate test forces the
tested function to belong to `Lʳ`, with the same norm bound. -/
theorem memLp_and_eLpNorm_le_of_bounded_conjugate_tests
    [IsFiniteMeasure μ] {r M : ℝ} (hr : 1 < r) (hM : 0 ≤ M)
    {g : α → ℝ} (hgMeas : Measurable g) (_hgInt : Integrable g μ)
    (htest : ∀ φ : α → ℝ, Measurable φ →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |φ x| ≤ C) →
      |∫ x, φ x * g x ∂μ| ≤
        M * (eLpNorm φ (ENNReal.ofReal (r / (r - 1))) μ).toReal) :
    MemLp g (ENNReal.ofReal r) μ ∧
      (eLpNorm g (ENNReal.ofReal r) μ).toReal ≤ M := by
  have hnormTrunc (n : ℕ) :
      (eLpNorm (truncatedAbs g n) (ENNReal.ofReal r) μ).toReal ≤ M := by
    let N := (eLpNorm (truncatedAbs g n) (ENNReal.ofReal r) μ).toReal
    have htestn := htest (signedTruncatedDualPower g r n)
      (signedTruncatedDualPower_measurable_bounded hgMeas hr n).1
      ⟨(n + 1 : ℝ) ^ (r - 1),
        Real.rpow_nonneg (by positivity) _,
        signedTruncatedDualPower_measurable_bounded hgMeas hr n |>.2⟩
    rw [integral_signedTruncatedDualPower_mul hgMeas hr n,
      eLpNorm_signedTruncatedDualPower hgMeas hr n] at htestn
    rw [← ENNReal.toReal_rpow] at htestn
    change |N ^ r| ≤ M * N ^ (r - 1) at htestn
    have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
    rw [abs_of_nonneg (Real.rpow_nonneg hN0 _)] at htestn
    by_cases hNz : N = 0
    · simpa [N, hNz] using hM
    · have hNpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hNz)
      have hsplit : N ^ r = N * N ^ (r - 1) := by
        calc
          N ^ r = N ^ (1 + (r - 1)) := by
            congr 1
            ring
          _ = N ^ (1 : ℝ) * N ^ (r - 1) := Real.rpow_add hNpos _ _
          _ = N * N ^ (r - 1) := by rw [Real.rpow_one]
      rw [hsplit] at htestn
      exact le_of_mul_le_mul_right htestn (Real.rpow_pos_of_pos hNpos _)
  have htruncNormENN (n : ℕ) :
      eLpNorm (truncatedAbs g n) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal M := by
    apply (ENNReal.toReal_le_toReal
      (memLp_truncatedAbs hgMeas n _).eLpNorm_ne_top ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hM]
    exact hnormTrunc n
  have hlim (x : α) :
      Tendsto (fun n => truncatedAbs g n x) atTop (𝓝 |g x|) := by
    apply tendsto_atTop_of_eventually_const
      (i₀ := Nat.ceil |g x|)
    intro n hn
    rw [truncatedAbs, Set.indicator_of_mem]
    have hceil : |g x| ≤ Nat.ceil |g x| := Nat.le_ceil _
    exact hceil.trans (by exact_mod_cast (hn.trans (Nat.le_add_right n 1)))
  have habsNorm : eLpNorm (fun x => |g x|) (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal M := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n => (measurable_truncatedAbs hgMeas n).aestronglyMeasurable)
      (fun x => |g x|) (continuous_abs.measurable.comp hgMeas).aestronglyMeasurable
      (ae_of_all _ hlim)).trans ?_
    exact liminf_le_of_frequently_le (Frequently.of_forall htruncNormENN)
  have habsLp : MemLp (fun x => |g x|) (ENNReal.ofReal r) μ :=
    habsNorm.trans_lt ENNReal.ofReal_lt_top
  have hnormEq : eLpNorm g (ENNReal.ofReal r) μ =
      eLpNorm (fun x => |g x|) (ENNReal.ofReal r) μ := by
    apply eLpNorm_congr_norm_ae hgMeas.aestronglyMeasurable
      (continuous_abs.measurable.comp hgMeas).aestronglyMeasurable
    exact ae_of_all _ fun x => by simp [Real.norm_eq_abs]
  have hgLp : MemLp g (ENNReal.ofReal r) μ := by
    rw [memLp_iff, hnormEq]
    exact habsLp.eLpNorm_lt_top
  refine ⟨hgLp, ?_⟩
  rw [hnormEq]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top habsNorm
  simpa [ENNReal.toReal_ofReal hM] using hreal

end

section
open Set Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The density forced by smooth tests is measurable, nonnegative, and integrable. -/
theorem rnDensity_of_smooth_tests (ν μ : Measure E)
    [ν.IsAddHaarMeasure] [IsFiniteMeasure μ] {U : Set E} (hU : IsOpen U)
    (hμU : μ Uᶜ = 0) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ U → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ C * (eLpNorm f p (ν.restrict U)).toReal) :
    let g := fun x => (μ.rnDeriv (ν.restrict U) x).toReal
    Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g (ν.restrict U) ∧
      (∀ f : E → ℝ, (∫ x, f x * g x ∂ν.restrict U) = ∫ x, f x ∂μ) ∧
      (∫ x, g x ∂ν.restrict U) = (μ univ).toReal := by
  have hac := absolutelyContinuous_of_smooth_tests ν μ hU hμU hp hpt hC htest
  refine ⟨(Measure.measurable_rnDeriv _ _).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · have hi := Measure.integrableOn_toReal_rnDeriv (μ := μ) (ν := ν.restrict U)
      (measure_ne_top μ univ)
    simpa using hi
  · intro f
    simpa only [mul_comm] using integral_toReal_rnDeriv_mul hac (f := f)
  · simpa only [measureReal_def] using Measure.integral_toReal_rnDeriv hac

/-- The Radon–Nikodym density has the sharp `Lʳ` bound on each compact interior subset. -/
theorem rnDensity_compact_norm_le (ν μ : Measure E)
    [ν.IsAddHaarMeasure] [IsFiniteMeasure μ] {U : Set E} (hU : IsOpen U)
    (hμU : μ Uᶜ = 0) {r C : ℝ} (hr : 1 < r) (hC : 0 ≤ C)
    (htest : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ U → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ C *
        (eLpNorm f (ENNReal.ofReal (r / (r - 1))) (ν.restrict U)).toReal)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    let g := fun x => (μ.rnDeriv (ν.restrict U) x).toReal
    MemLp g (ENNReal.ofReal r) ((ν.restrict U).restrict K) ∧
      (eLpNorm g (ENNReal.ofReal r) ((ν.restrict U).restrict K)).toReal ≤ C := by
  let p := ENNReal.ofReal (r / (r - 1))
  have hp : 1 ≤ p := by
    apply ENNReal.one_le_ofReal.mpr
    exact (le_div_iff₀ (by linarith)).2 (by linarith)
  have hpt : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hac := absolutelyContinuous_of_smooth_tests ν μ hU hμU hp hpt hC htest
  have hprops := rnDensity_of_smooth_tests ν μ hU hμU hp hpt hC htest
  let g := fun x => (μ.rnDeriv (ν.restrict U) x).toReal
  have hfin : IsFiniteMeasure ((ν.restrict U).restrict K) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.restrict_eq_self ν hKU]
    exact hK.measure_lt_top⟩
  have : IsFiniteMeasureOnCompacts (ν + μ) := finiteOnCompacts_add ν μ
  apply memLp_and_eLpNorm_le_of_bounded_conjugate_tests hr hC hprops.1
    hprops.2.2.1.restrict
  intro φ hφ hφbound
  obtain ⟨M, hM, hφM⟩ := hφbound
  let f := K.indicator φ
  have hf : Measurable f := hφ.indicator hK.measurableSet
  have hfK : Function.support f ⊆ K := Set.support_indicator_subset
  have hfM : ∀ x, |f x| ≤ M := by
    intro x
    by_cases hx : x ∈ K
    · simpa [f, hx] using hφM x
    · simpa [f, hx] using hM
  have hfp := memLp_of_bounded_compact_support (ν + μ) hf hK hfK hfM p
  have hb := abs_integral_le_of_smooth_tests_compact ν μ hU hp hpt hC htest
    hfp hK hKU hfK
  have hpair : (∫ x, φ x * g x ∂(ν.restrict U).restrict K) = ∫ x, f x ∂μ := by
    rw [show (fun x => φ x * g x) = (fun x => g x * φ x) by
      funext x; exact mul_comm _ _]
    change (∫ x in K, (μ.rnDeriv (ν.restrict U) x).toReal * φ x ∂ν.restrict U) = _
    rw [setIntegral_toReal_rnDeriv_mul hac hK.measurableSet,
      ← integral_indicator hK.measurableSet]
  rw [hpair]
  simpa only [f, eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet] using hb
end

end HypoellipticAleksandrov.KineticAleksandrov.Occupation
