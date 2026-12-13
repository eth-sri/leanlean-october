module

public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.MajorantAbstract
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Order.Real
public import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Occupation
open Set

section
open MeasureTheory Metric
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A smooth compact cutoff equals one on a prescribed compact subset of an open set. -/
theorem exists_test_cutoff {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨δ, hδ, hdouble, χ, hs, h01, h1, h0⟩ := exists_smooth_cutoff hU hK hKU
  have hcompact : IsCompact (cthickening δ K) := hK.cthickening
  have hc : HasCompactSupport χ := HasCompactSupport.intro hcompact h0
  have hsupport : tsupport χ ⊆ cthickening δ K :=
    closure_minimal (fun x hx => by
      by_contra hn
      exact hx (h0 x hn)) isClosed_cthickening
  refine ⟨χ, hs, hc, hsupport.trans ?_, h01, h1⟩
  exact (cthickening_mono (by linarith) K).trans hdouble

/-- A compactly supported `Lp` function admits continuous approximants supported inside `U`. -/
theorem exists_continuous_test_approximation (η : Measure E)
    [η.Regular] {p : ℝ≥0∞} (hpt : p ≠ ∞)
    {f : E → ℝ} (hfp : MemLp f p η) {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hfK : Function.support f ⊆ K)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      eLpNorm (g - f) p η ≤ ε := by
  obtain ⟨χ, hs, hc, hχU, h01, h1⟩ := exists_test_cutoff hK hU hKU
  obtain ⟨a, _hac, han, ha, _hap⟩ :=
    hfp.exists_hasCompactSupport_eLpNorm_sub_le hpt hε
  refine ⟨fun x => χ x * a x, hs.continuous.mul ha, hc.mul_right,
    tsupport_mul_subset_left.trans hχU, ?_⟩
  have heq : (fun x => χ x * a x) - f = fun x => χ x * (a x - f x) := by
    funext x
    by_cases hx : f x = 0
    · simp [hx]
    · have hxK : x ∈ K := hfK hx
      simp [h1 x hxK]
  rw [heq]
  refine (eLpNorm_mono_ae (g := a - f)
    (hs.continuous.aestronglyMeasurable.mul (ha.aestronglyMeasurable.sub
      hfp.aestronglyMeasurable)) (Filter.Eventually.of_forall fun x => ?_)).trans ?_
  · change ‖χ x * (a x - f x)‖ ≤ ‖a x - f x‖
    rw [norm_mul, Real.norm_of_nonneg (h01 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h01 x).2
  · simpa only [eLpNorm_sub_comm] using han

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Finite-measure `Lp` convergence, for `p ≥ 1`, implies `L¹` convergence. -/
theorem tendsto_eLpNorm_one_of_finite (μ : Measure E) [IsFiniteMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℕ → E → ℝ} {f : E → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (F n - f) μ)
    (h : Filter.Tendsto (fun n => eLpNorm (F n - f) p μ)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => eLpNorm (F n - f) 1 μ) Filter.atTop (nhds 0) := by
  let a := μ univ ^ (1 - 1 / p.toReal)
  have ha : a ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · have hpReal : 0 ≤ p.toReal := ENNReal.toReal_nonneg
      by_cases hpt : p = ∞
      · simp [hpt]
      · have hpr : 1 ≤ p.toReal := by
          simpa using ENNReal.toReal_mono hpt hp
        have hi : 1 / p.toReal ≤ 1 :=
          (div_le_one (by linarith)).2 hpr
        linarith
    · exact measure_ne_top μ univ
  have ht := ENNReal.Tendsto.mul_const h (Or.inr ha)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  exact Filter.Eventually.of_forall fun n => by
    simpa [a] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hmeas n)
end

section
open MeasureTheory
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Positive smooth-test bounds extend sharply to continuous compactly supported tests. -/
theorem integral_le_of_smooth_tests (ν μ : Measure E) [ν.IsAddHaarMeasure]
    [IsFiniteMeasure μ] {U : Set E} (hU : IsOpen U) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ U → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ C * (eLpNorm f p (ν.restrict U)).toReal)
    {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂μ) ≤ C * (eLpNorm f p (ν.restrict U)).toReal := by
  have hfp : MemLp f p (ν.restrict U) := hf.memLp_of_hasCompactSupport hfc
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (C + 1) := div_pos hε (by positivity)
  obtain ⟨g, hgs, hgc, hgU, hg0, hfg, hgn⟩ :=
    exists_smooth_majorant_toReal_le ν hU hfc hfs hf.continuousOn
      (fun x _ => hf0 x) (Filter.Eventually.of_forall fun _ => le_rfl)
      hp hpt hfp hδ
  have hfg' : ∀ x, f x ≤ g x := by
    intro x
    by_cases hx : x ∈ tsupport f
    · exact hfg x hx
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact hg0 x
  calc
    (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ :=
      integral_mono (hf.integrable_of_hasCompactSupport hfc)
        (hgs.continuous.integrable_of_hasCompactSupport hgc) hfg'
    _ ≤ C * (eLpNorm g p (ν.restrict U)).toReal := htest g hgs hgc hgU hg0
    _ ≤ C * ((eLpNorm f p (ν.restrict U)).toReal + ε / (C + 1)) :=
      mul_le_mul_of_nonneg_left hgn hC
    _ ≤ C * (eLpNorm f p (ν.restrict U)).toReal + ε := by
      have hmul : C * (ε / (C + 1)) ≤ ε := by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
      nlinarith

/-- Positive smooth-test bounds control the absolute integral of signed continuous tests. -/
theorem abs_integral_le_of_smooth_tests (ν μ : Measure E) [ν.IsAddHaarMeasure]
    [IsFiniteMeasure μ] {U : Set E} (hU : IsOpen U) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ U → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ C * (eLpNorm f p (ν.restrict U)).toReal)
    {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U) :
    |∫ x, f x ∂μ| ≤ C * (eLpNorm f p (ν.restrict U)).toReal := by
  have ha := hf.abs
  have hac := hfc.norm
  have has : tsupport (fun x => |f x|) ⊆ U :=
    (closure_mono (fun x hx => by
      exact fun hz => hx (by simp [hz]))).trans hfs
  have hb := integral_le_of_smooth_tests ν μ hU hp hpt hC htest
    ha hac has (fun x => abs_nonneg (f x))
  have hn : eLpNorm (fun x => |f x|) p (ν.restrict U) =
      eLpNorm f p (ν.restrict U) := by
    simpa using eLpNorm_norm f hf.aestronglyMeasurable
  rw [hn] at hb
  have hi : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
    simpa using norm_integral_le_integral_norm f
  exact hi.trans hb
end

section
open MeasureTheory Filter
open scoped Topology
/-- A smooth step: `0` on `(-∞, 1]`, `1` on `[2, ∞)`. -/
def layerStep (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

/-- The derivative of the smooth step, supported in `[1,2]` with total mass one. -/
def layerKernel : ℝ → ℝ := deriv layerStep

theorem contDiff_layerStep : ContDiff ℝ (⊤ : ℕ∞) layerStep :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem layerStep_of_le {s : ℝ} (h : s ≤ 1) : layerStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem layerStep_of_ge {s : ℝ} (h : 2 ≤ s) : layerStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem hasDerivAt_layerStep (s : ℝ) : HasDerivAt layerStep (layerKernel s) s :=
  ((contDiff_layerStep.differentiable (by simp)) s).hasDerivAt

theorem continuous_layerKernel : Continuous layerKernel :=
  contDiff_layerStep.continuous_deriv (by simp)

theorem layerKernel_eq_zero_of_le {s : ℝ} (h : s ≤ 1) : layerKernel s = 0 := by
  have hz : ∀ x ∈ Iio (1 : ℝ), layerKernel x = 0 := by
    intro x hx
    have hev : layerStep =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using layerStep_of_le (le_of_lt hy)
    exact (hev.deriv_eq).trans (deriv_const _ _)
  have hcl : IsClosed {x | layerKernel x = 0} := isClosed_eq continuous_layerKernel continuous_const
  have := closure_minimal (fun x hx => hz x hx) hcl
  rw [closure_Iio] at this
  exact this h

theorem layerKernel_eq_zero_of_ge {s : ℝ} (h : 2 ≤ s) : layerKernel s = 0 := by
  have hz : ∀ x ∈ Ioi (2 : ℝ), layerKernel x = 0 := by
    intro x hx
    have hev : layerStep =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using layerStep_of_ge (le_of_lt hy)
    exact (hev.deriv_eq).trans (deriv_const _ _)
  have hcl : IsClosed {x | layerKernel x = 0} := isClosed_eq continuous_layerKernel continuous_const
  have := closure_minimal (fun x hx => hz x hx) hcl
  rw [closure_Ioi] at this
  exact this h

theorem hasCompactSupport_layerKernel : HasCompactSupport layerKernel := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2))
  intro x hx
  by_cases h : x ≤ 1
  · exact layerKernel_eq_zero_of_le h
  · exact layerKernel_eq_zero_of_ge (by
      by_contra h2
      exact hx ⟨le_of_lt (not_le.1 h), le_of_lt (not_le.1 h2)⟩)

theorem integrable_layerKernel : Integrable layerKernel :=
  continuous_layerKernel.integrable_of_hasCompactSupport hasCompactSupport_layerKernel

/-- The smooth step has total derivative mass one. -/
theorem integral_layerKernel : ∫ s, layerKernel s = 1 := by
  have h0 : Tendsto layerStep atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Iic_mem_atBot (1 : ℝ)] with y hy using (layerStep_of_le hy).symm
  have h1 : Tendsto layerStep atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ici_mem_atTop (2 : ℝ)] with y hy using (layerStep_of_ge hy).symm
  have := integral_of_hasDerivAt_of_tendsto hasDerivAt_layerStep integrable_layerKernel h0 h1
  simpa using this

/-- The kernel is bounded. -/
theorem exists_bound_layerKernel : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, |layerKernel s| ≤ M := by
  obtain ⟨M, hM⟩ := continuous_layerKernel.bounded_above_of_compact_support
    hasCompactSupport_layerKernel
  exact ⟨max M 0, le_max_right _ _, fun s => by
    simpa only [Real.norm_eq_abs] using (hM s).trans (le_max_left _ _)⟩

/-- The affine substitution `t = r - h s` against the rescaled kernel. -/
theorem integral_layer_substitution (r h : ℝ) (hh : 0 < h) (F : ℝ → ℝ) :
    ∫ t, h⁻¹ * layerKernel ((r - t) / h) * F t =
      ∫ s, layerKernel s * F (r - h * s) := by
  set g : ℝ → ℝ := fun t => h⁻¹ * layerKernel ((r - t) / h) * F t with hg
  have h1 := (integral_sub_left_eq_self g volume r).symm
  have h2 : ∫ x, g (r - x) = h • ∫ s, g (r - h * s) := by
    have := Measure.integral_comp_mul_left (fun x => g (r - x)) h
    simp only [abs_inv, abs_of_pos hh] at this
    rw [this, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  have h3 : ∀ s, g (r - h * s) = h⁻¹ * (layerKernel s * F (r - h * s)) := by
    intro s
    simp only [hg, sub_sub_cancel]
    rw [mul_div_cancel_left₀ _ hh.ne']
    ring
  rw [h1, h2]
  simp_rw [h3]
  rw [integral_const_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
end

section
open MeasureTheory Filter
open scoped Topology
variable {E : Type*} [MeasurableSpace E]

/-- Where the kernel is nonzero, the rescaled argument lies in `(1,2)`. -/
theorem layerKernel_ne_zero_mem {s : ℝ} (h : layerKernel s ≠ 0) : 1 < s ∧ s < 2 := by
  constructor
  · by_contra h1
    exact h (layerKernel_eq_zero_of_le (not_lt.1 h1))
  · by_contra h2
    exact h (layerKernel_eq_zero_of_ge (not_lt.1 h2))

/-- For a fixed `w`, the inner layer integral converges to `m₀ w`. -/
theorem layer_inner_tendsto (r : ℝ) (m : ℝ → ℝ) (hm : Measurable m) (M : ℝ)
    (hM : ∀ t, |m t| ≤ M) (m₀ : ℝ) (hlim : Tendsto m (𝓝[<] r) (𝓝 m₀)) :
    Tendsto (fun h : ℝ => ∫ s, layerKernel s * m (r - h * s)) (𝓝[>] 0) (𝓝 m₀) := by
  have hbound :=
    integrable_layerKernel.norm.mul_const M
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (l := 𝓝[>] (0 : ℝ))
    (F := fun (h : ℝ) s => layerKernel s * m (r - h * s)) (f := fun s => layerKernel s * m₀)
    (fun s => |layerKernel s| * M)
    (Eventually.of_forall fun h =>
      (continuous_layerKernel.measurable.mul
        (hm.comp (measurable_const.sub (measurable_const.mul measurable_id)))).aestronglyMeasurable)
    (Eventually.of_forall fun h => Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _))
    hbound
    (Eventually.of_forall fun s => by
      by_cases hs : layerKernel s = 0
      · simp only [hs, zero_mul]
        exact tendsto_const_nhds
      · have hs1 := (layerKernel_ne_zero_mem hs).1
        have : Tendsto (fun h : ℝ => r - h * s) (𝓝[>] 0) (𝓝[<] r) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have hc : Continuous fun h : ℝ => r - h * s := by fun_prop
            have := hc.tendsto 0
            simp at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with h hh
            simp only [mem_Iio]
            have : 0 < h * s := mul_pos hh (by linarith)
            linarith
        exact (hlim.comp this).const_mul _)
  simpa [integral_mul_const, integral_layerKernel] using h

/-- **The terminal-layer limit.**  The averages of `m` against the rescaled layer kernel at `t = r`
converge to the integral of the left limit `m₀`. -/
theorem layer_prod_tendsto (ν : Measure E) [SigmaFinite ν] (r : ℝ) (m : ℝ × E → ℝ)
    (hm : Measurable m) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, |m q| ≤ M) (K : Set E)
    (hK : MeasurableSet K) (hKν : ν K < ⊤) (hmK : ∀ t w, w ∉ K → m (t, w) = 0) (m₀ : E → ℝ)
    (hlim : ∀ w, Tendsto (fun t => m (t, w)) (𝓝[<] r) (𝓝 (m₀ w))) :
    Tendsto (fun h : ℝ =>
        ∫ q, h⁻¹ * layerKernel ((r - q.1) / h) * m q ∂((volume : Measure ℝ).prod ν))
      (𝓝[>] 0) (𝓝 (∫ w, m₀ w ∂ν)) := by
  obtain ⟨Mρ, hMρ0, hMρ⟩ := exists_bound_layerKernel
  have hG : ∀ h : ℝ, Measurable (fun q : ℝ × E => h⁻¹ * layerKernel ((r - q.1) / h) * m q) :=
    fun h => (measurable_const.mul (continuous_layerKernel.measurable.comp
      ((measurable_const.sub measurable_fst).div_const h))).mul hm
  have hGint : ∀ h : ℝ, 0 < h →
      Integrable (fun q : ℝ × E => h⁻¹ * layerKernel ((r - q.1) / h) * m q)
        ((volume : Measure ℝ).prod ν) := by
    intro h hh
    have h1 : Integrable ((Icc (r - 2 * h) (r - h)).indicator (fun _ => (1 : ℝ))) :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    have h2 : Integrable (K.indicator (fun _ => (1 : ℝ))) ν :=
      (integrable_indicator_iff hK).2 (integrableOn_const hKν.ne)
    have h3 := (h1.mul_prod h2).const_mul (h⁻¹ * Mρ * M)
    refine h3.mono' (hG h).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have hb0 : 0 ≤ (h⁻¹ * Mρ * M) * ((Icc (r - 2 * h) (r - h)).indicator (fun _ => (1 : ℝ)) q.1 *
        K.indicator (fun _ => (1 : ℝ)) q.2) :=
      mul_nonneg (by positivity) (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (indicator_nonneg (fun _ _ => zero_le_one) _))
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hw : q.2 ∈ K
    · by_cases ht : layerKernel ((r - q.1) / h) = 0
      · rw [ht, abs_zero, mul_zero, zero_mul]
        exact hb0
      · have hmem := layerKernel_ne_zero_mem ht
        have hq1 : q.1 ∈ Icc (r - 2 * h) (r - h) := by
          obtain ⟨a1, a2⟩ := hmem
          rw [lt_div_iff₀ hh] at a1
          rw [div_lt_iff₀ hh] at a2
          constructor <;> linarith
        simp only [indicator_of_mem hq1, indicator_of_mem hw, mul_one, abs_inv, abs_of_pos hh]
        gcongr
        · exact hMρ _
        · exact hM q
    · rw [hmK q.1 q.2 hw, abs_zero, mul_zero]
      exact hb0
  have hEq : ∀ h : ℝ, 0 < h →
      ∫ q, h⁻¹ * layerKernel ((r - q.1) / h) * m q ∂((volume : Measure ℝ).prod ν) =
        ∫ w, ∫ s, layerKernel s * m (r - h * s, w) ∂volume ∂ν := by
    intro h hh
    rw [integral_prod_symm _ (hGint h hh)]
    congr 1
    funext w
    exact integral_layer_substitution r h hh (fun t => m (t, w))
  have hΦ : Tendsto (fun h : ℝ => ∫ w, ∫ s, layerKernel s * m (r - h * s, w) ∂volume ∂ν)
      (𝓝[>] 0) (𝓝 (∫ w, m₀ w ∂ν)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := ν) (l := 𝓝[>] (0 : ℝ))
      (F := fun (h : ℝ) w => ∫ s, layerKernel s * m (r - h * s, w) ∂volume) (f := m₀)
      (fun w => ((∫ s, |layerKernel s|) * M) * K.indicator (fun _ => (1 : ℝ)) w)
      (Eventually.of_forall fun h => by
        have hm' : Measurable (fun q : ℝ × E => layerKernel q.1 * m (r - h * q.1, q.2)) :=
          (continuous_layerKernel.measurable.comp measurable_fst).mul
            (hm.comp ((measurable_const.sub (measurable_const.mul measurable_fst)).prodMk
              measurable_snd))
        exact (hm'.stronglyMeasurable.integral_prod_left' (μ := (volume : Measure ℝ))
          ).aestronglyMeasurable)
      (Eventually.of_forall fun h => Eventually.of_forall fun w => by
        by_cases hw : w ∈ K
        · simp only [indicator_of_mem hw, mul_one]
          calc ‖∫ s, layerKernel s * m (r - h * s, w)‖
              ≤ ∫ s, ‖layerKernel s * m (r - h * s, w)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ s, |layerKernel s| * M := by
              apply integral_mono_of_nonneg (Eventually.of_forall fun s => norm_nonneg _)
                (integrable_layerKernel.norm.mul_const M)
              exact Eventually.of_forall fun s => by
                dsimp only
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
            _ = (∫ s, |layerKernel s|) * M := by rw [integral_mul_const]
        · simp only [hmK _ _ hw, mul_zero, integral_zero, norm_zero, indicator_of_notMem hw]
          exact le_rfl)
      (((integrable_indicator_iff hK).2 (integrableOn_const hKν.ne)).const_mul _)
      (Eventually.of_forall fun w => layer_inner_tendsto r (fun t => m (t, w))
        (hm.comp (measurable_id.prodMk measurable_const)) M (fun t => hM _) (m₀ w) (hlim w))
    exact hdom
  refine hΦ.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (hEq h hh).symm

/-- The smooth step tends to one at `+∞`. -/
theorem tendsto_layerStep_atTop : Tendsto layerStep atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Ici_mem_atTop (2 : ℝ)] with y hy using (layerStep_of_ge hy).symm

section Identity

variable [TopologicalSpace E] [BorelSpace E] [T2Space E] [SecondCountableTopology E]
  (ν : Measure E) [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν]

/-- **Terminal-layer identity.**  If the cut-off weak identities hold for every layer width `h`,
then in the limit the weak identity holds on the open slab `t < r`, with the terminal trace
`m₀` as boundary term. -/
theorem layer_slice_identity (r : ℝ) (U Ψ Λ : ℝ × E → ℝ) (hU : Measurable U) (C : ℝ)
    (hC0 : 0 ≤ C) (hUb : ∀ q, |U q| ≤ C) (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ)
    (hΛ : Continuous Λ) (hΛc : HasCompactSupport Λ)
    (hI : ∀ h : ℝ, 0 < h →
      ∫ q, layerStep ((r - q.1) / h) * (U q * Λ q) ∂((volume : Measure ℝ).prod ν) +
        ∫ q, h⁻¹ * layerKernel ((r - q.1) / h) * (U q * Ψ q)
          ∂((volume : Measure ℝ).prod ν) = 0)
    (m₀ : E → ℝ)
    (hlim : ∀ w, Tendsto (fun t => U (t, w) * Ψ (t, w)) (𝓝[<] r) (𝓝 (m₀ w))) :
    ∫ q, {q : ℝ × E | q.1 < r}.indicator (fun q => U q * Λ q) q
        ∂((volume : Measure ℝ).prod ν) + ∫ w, m₀ w ∂ν = 0 := by
  obtain ⟨MΨ, hMΨ⟩ := hΨ.bounded_above_of_compact_support hΨc
  have hMΨ0 : 0 ≤ max MΨ 0 := le_max_right _ _
  have hKc := hΨc.image continuous_snd
  have hmeasΛ : Measurable Λ := hΛ.measurable
  have hΛint : Integrable Λ ((volume : Measure ℝ).prod ν) := by
    have : Integrable Λ (volume.prod ν) := hΛ.integrable_of_hasCompactSupport hΛc
    exact this
  have h1 : Tendsto (fun h : ℝ => ∫ q, layerStep ((r - q.1) / h) * (U q * Λ q)
      ∂((volume : Measure ℝ).prod ν)) (𝓝[>] 0)
      (𝓝 (∫ q, {q : ℝ × E | q.1 < r}.indicator (fun q => U q * Λ q) q
        ∂((volume : Measure ℝ).prod ν))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure ℝ).prod ν) (l := 𝓝[>] (0 : ℝ))
      (F := fun (h : ℝ) q => layerStep ((r - q.1) / h) * (U q * Λ q))
      (f := {q : ℝ × E | q.1 < r}.indicator (fun q => U q * Λ q))
      (fun q => C * |Λ q|) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun h => ?_
      exact ((contDiff_layerStep.continuous.measurable.comp
        ((measurable_const.sub measurable_fst).div_const h)).mul
          (hU.mul hmeasΛ)).aestronglyMeasurable
    · refine Eventually.of_forall fun h => Eventually.of_forall fun q => ?_
      have h0 : 0 ≤ layerStep ((r - q.1) / h) := Real.smoothTransition.nonneg _
      have h1 : layerStep ((r - q.1) / h) ≤ 1 := Real.smoothTransition.le_one _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0]
      have := hUb q
      calc layerStep ((r - q.1) / h) * (|U q| * |Λ q|) ≤ 1 * (C * |Λ q|) := by
            gcongr
        _ = C * |Λ q| := one_mul _
    · exact (hΛint.norm.const_mul C)
    · refine Eventually.of_forall fun q => ?_
      by_cases hq : q.1 < r
      · rw [indicator_of_mem (show q ∈ {q : ℝ × E | q.1 < r} from hq)]
        have ht : Tendsto (fun h : ℝ => (r - q.1) / h) (𝓝[>] 0) atTop := by
          simp only [div_eq_mul_inv]
          exact tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.2 hq)
        have := (tendsto_layerStep_atTop.comp ht).mul_const (U q * Λ q)
        simpa using this
      · rw [indicator_of_notMem (show q ∉ {q : ℝ × E | q.1 < r} from hq)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        have : (r - q.1) / h ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hq]) (le_of_lt hh)
        rw [layerStep_of_le (by linarith)]
        simp
  have hKm := hKc.isClosed.measurableSet
  have h2 := layer_prod_tendsto ν r (fun q => U q * Ψ q) (hU.mul hΨ.measurable)
    (C * max MΨ 0) (mul_nonneg hC0 hMΨ0)
    (fun q => by
      rw [abs_mul]
      refine mul_le_mul (hUb q) ?_ (abs_nonneg _) hC0
      simpa only [Real.norm_eq_abs] using (hMΨ q).trans (le_max_left _ _))
    (Prod.snd '' tsupport Ψ) hKm hKc.measure_lt_top
    (fun t w hw => by
      have : Ψ (t, w) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hw ⟨_, h, rfl⟩)
      simp [this])
    m₀ hlim
  have h3 := h1.add h2
  have h4 : Tendsto (fun h : ℝ =>
      ∫ q, layerStep ((r - q.1) / h) * (U q * Λ q) ∂((volume : Measure ℝ).prod ν) +
        ∫ q, h⁻¹ * layerKernel ((r - q.1) / h) * (U q * Ψ q)
          ∂((volume : Measure ℝ).prod ν)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hI h hh).symm
  exact tendsto_nhds_unique h3 h4

end Identity
end

/-- A uniform half-supremum bound absorbs to twice the source bound. -/
theorem wholeSpace_absorb {α : Type*} {A : Set α} {W : α → ℝ} {M : ℝ}
    (hne : A.Nonempty)
    (hpoint : ∀ x ∈ A, W x ≤ M + sSup (W '' A) / 2) :
    sSup (W '' A) ≤ 2 * M := by
  have hsup : sSup (W '' A) ≤ M + sSup (W '' A) / 2 := by
    apply csSup_le (hne.image W)
    rintro _ ⟨x, hx, rfl⟩
    exact hpoint x hx
  linarith only [hsup]

end HypoellipticAleksandrov.KineticAleksandrov.Occupation
