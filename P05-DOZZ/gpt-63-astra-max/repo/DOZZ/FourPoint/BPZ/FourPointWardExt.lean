/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WirtingerG

@[expose] public noncomputable section

section

/-! # A singular negative moment of the four-point mass

For `z ∉ {0, 1}` and `q ≥ 1`, `E[I^{-q} ∫ (1 + |x − z|^{-2}) k dM] < ∞`. Away from `z` the
integrand is a multiple of `k`, giving `E[I^{1-q}] < ∞`. Near `z` the weight is
`|x − z|^{γχ − 2}` times a bounded factor, and the rooted bound reduces the expectation to the
Lebesgue integral of `|x − z|^{γχ − 2}` over a disk, which is finite since `γχ > 0`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

theorem continuousOn_bpzBaseWeight :
    ContinuousOn (bpzBaseWeight γ χ α₁ α₂ α₃) {x | x ≠ 0 ∧ x ≠ 1} := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  exact ((continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx.1))).mul
    ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.rpow_const
      (Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx.2))))).mul
    (bpz_continuous_normPlus.continuousAt.rpow_const (Or.inl (bpz_normPlus_pos x).ne'))

/-- The base factor is bounded near a regular root. -/
theorem bpz_base_bdd_near {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Metric.closedBall z r, bpzBaseWeight γ χ α₁ α₂ α₃ x ≤ C := by
  set r : ℝ := min ‖z‖ ‖z - 1‖ / 2 with hr
  have hz0' := norm_pos_iff.mpr hz0
  have hz1' := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hr0 : 0 < r := by positivity
  have hsub : Metric.closedBall z r ⊆ {x | x ≠ 0 ∧ x ≠ 1} := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hm1 := min_le_left ‖z‖ ‖z - 1‖
    have hm2 := min_le_right ‖z‖ ‖z - 1‖
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, zero_sub, norm_neg] at hx; linarith
    · rw [h, ← norm_neg, neg_sub] at hx; linarith
  obtain ⟨C, hC⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn
    (continuousOn_bpzBaseWeight.mono hsub)
  refine ⟨r, hr0, max C 0, le_max_right _ _, fun x hx => ?_⟩
  have := hC x hx
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

theorem bpzSoftWeight_zero_norm (z x : ℂ) :
    bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x = ‖x - z‖ ^ (γ * χ) * bpzBaseWeight γ χ α₁ α₂ α₃ x := by
  unfold bpzSoftWeight
  conv_lhs => lhs; lhs; rhs; norm_num
  rw [add_zero, Complex.normSq_eq_norm_sq, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _)]
  congr 2
  push_cast
  ring

theorem bpz_rpow_neg_mul_le_rpow_sub (x : ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    x ^ (-q) * x ≤ x ^ (-(q - 1)) := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  rcases eq_or_ne x ⊤ with rfl | ht
  · rw [ENNReal.top_rpow_of_neg (by linarith), zero_mul]; exact zero_le
  · refine le_of_eq ?_
    calc x ^ (-q) * x = x ^ (-q) * x ^ (1 : ℝ) := by simp
      _ = x ^ (-q + 1) := (ENNReal.rpow_add _ _ h0 ht).symm
    ring_nf

/-- **A singular negative moment of the four-point mass.** -/
theorem bpz_singular_moment_lt_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hχ : 0 < χ) {q : ℝ} (hq1 : 1 ≤ q) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) :
    ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ^ (-q) *
      ∫⁻ x, ENNReal.ofReal ((1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) ∂M ω
        ∂P < ⊤ := by
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨r, hr0, CB, hCB0, hCB⟩ := bpz_base_bdd_near (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂)
    (α₃ := α₃) hz0 hz1
  set k : ℂ → ℝ := bpzSoftWeight γ χ α₁ α₂ α₃ 0 z with hk
  have hkm : Measurable k := measurable_bpzSoftWeight 0 z
  have hk0 : ∀ x, 0 ≤ k x := bpzSoftWeight_nonneg 0 z
  set B : Set ℂ := Metric.closedBall z r with hB
  set f : ℂ → ℝ≥0∞ := B.indicator fun x => ENNReal.ofReal (CB * ‖x - z‖ ^ (γ * χ - 2)) with hf
  have hfm : Measurable f :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_id.sub measurable_const).norm.pow_const _))).indicator measurableSet_closedBall
  -- the pointwise splitting
  have hpt : ∀ x, ENNReal.ofReal ((1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) ≤
      ENNReal.ofReal (1 + r ^ (-2 : ℝ)) * ENNReal.ofReal (k x) + f x := by
    intro x
    rcases eq_or_ne x z with rfl | hxz
    · have : k x = 0 := by
        rw [hk, bpzSoftWeight_zero_norm, sub_self, norm_zero,
          Real.zero_rpow (by positivity), zero_mul]
      rw [this, mul_zero, ENNReal.ofReal_zero]; exact zero_le
    have hxz' : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
    by_cases hxB : x ∈ B
    · have hfx : f x = ENNReal.ofReal (CB * ‖x - z‖ ^ (γ * χ - 2)) := Set.indicator_of_mem hxB _
      have hsing : ‖x - z‖ ^ (-2 : ℝ) * k x ≤ CB * ‖x - z‖ ^ (γ * χ - 2) := by
        rw [hk, bpzSoftWeight_zero_norm, ← mul_assoc, ← Real.rpow_add hxz']
        conv_lhs => lhs; rhs; equals γ * χ - 2 => ring
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hCB x hxB) (Real.rpow_nonneg hxz'.le _)
      rw [hfx, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (mul_nonneg (by positivity) (hk0 x)) (mul_nonneg hCB0 (Real.rpow_nonneg (norm_nonneg _) _))]
      apply ENNReal.ofReal_le_ofReal
      have : k x ≤ (1 + r ^ (-2 : ℝ)) * k x := by
        have := Real.rpow_nonneg hr0.le (-2 : ℝ)
        nlinarith [hk0 x]
      nlinarith
    · have hfx : f x = 0 := Set.indicator_of_notMem hxB _
      rw [hfx, add_zero, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hrx : r ≤ ‖x - z‖ := by
        rw [hB, Metric.mem_closedBall, dist_eq_norm, not_le] at hxB; exact hxB.le
      have : ‖x - z‖ ^ (-2 : ℝ) ≤ r ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hr0 hrx (by norm_num)
      bound
  -- integrate over the chaos
  have hint : ∀ ω, ∫⁻ x, ENNReal.ofReal ((1 + ‖x - z‖ ^ (-2 : ℝ)) * k x) ∂M ω ≤
      ENNReal.ofReal (1 + r ^ (-2 : ℝ)) * bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z + ∫⁻ x, f x ∂M ω := by
    intro ω
    refine le_of_le_of_eq (lintegral_mono hpt) ?_
    rw [lintegral_add_right _ hfm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  -- the two expectations
  obtain ⟨Bq, hBq, hBqz⟩ := bpzMass_negMoment_uniform (χ := χ) (α₁ := α₁) (α₂ := α₂)
    (α₃ := α₃) P X hX hγ hγ2 M hM ‖z‖ (norm_nonneg z) (q - 1) (by linarith)
  obtain ⟨C, hC0, hCz⟩ := bpz_near_root_bound (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
    P X hX hγ hγ2 M hM (norm_nonneg z) hq0
  have h1 : ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ^ (-q) *
      (ENNReal.ofReal (1 + r ^ (-2 : ℝ)) * bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z) ∂P < ⊤ := by
    calc _ = ENNReal.ofReal (1 + r ^ (-2 : ℝ)) *
          ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ^ (-q) * bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ∂P := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; funext ω; ring
      _ ≤ ENNReal.ofReal (1 + r ^ (-2 : ℝ)) * Bq := by
          gcongr
          exact le_trans (lintegral_mono fun ω => bpz_rpow_neg_mul_le_rpow_sub _ hq1) (hBqz z le_rfl 0 le_rfl zero_le_one)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBq
  have h2 : ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ^ (-q) * ∫⁻ x, f x ∂M ω ∂P < ⊤ := by
    refine lt_of_le_of_lt (hCz z le_rfl 0 le_rfl zero_le_one f hfm) ?_
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hball : ∫⁻ x, f x ∂volume ≤ ENNReal.ofReal CB *
        ∫⁻ x in Metric.ball z (2 * r), ENNReal.ofReal (‖x - z‖ ^ (γ * χ - 2)) := by
      rw [hf, lintegral_indicator measurableSet_closedBall]
      refine le_of_eq_of_le ?_ (mul_le_mul_right (lintegral_mono_set
        (Metric.closedBall_subset_ball (show r < 2 * r by linarith))) _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; funext x
      rw [ENNReal.ofReal_mul hCB0]
    refine lt_of_le_of_lt hball (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact lt_of_le_of_lt (bpz_lintegral_ball_rpow_le (by nlinarith)
      (by positivity) z) ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (b := ∫⁻ ω, (bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ^ (-q) *
    (ENNReal.ofReal (1 + r ^ (-2 : ℝ)) * bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z) +
    bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ^ (-q) * ∫⁻ x, f x ∂M ω) ∂P) ?_ ?_
  · refine lintegral_mono fun ω => ?_
    rw [← mul_add]
    gcongr
    exact hint ω
  refine lt_of_eq_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)
  refine lintegral_add_left' ?_ _
  exact ((gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM _
    (ENNReal.measurable_ofReal.comp hkm)).pow_const _).mul (aemeasurable_const.mul (gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM
    _ (ENNReal.measurable_ofReal.comp hkm)))

end DOZZ.Proofs

end

section

/-! # Extension of the four-point Ward identity to limits of test functions

If compactly supported test functions `φ_n` agree eventually with `φ` near every regular point
and satisfy bounds singular only at `z`,

  `|∂_v(φ_n k̃)| ≤ A (1 + |x − z|^{-2}) k̃`,
  `|(φ_n(x) − φ_n(y)) K_v(x − y)| ≤ A (1 + |x − z|^{-2} + |y − z|^{-2})`,

then the Ward identity passes to `φ` by dominated convergence, the dominating function being
`E[I^{-q} ∫ (1 + |x − z|^{-2}) k dM] < ∞`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- Almost surely the singular weight `(1 + |x − z|^{-2}) k` is integrable and the four-point mass
is positive and finite. -/
theorem bpz_singular_integrable_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    {q : ℝ} (hq1 : 1 ≤ q) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∀ᵐ ω ∂P, Integrable (fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) *
        bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) (M ω) ∧
      0 < bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ∧ bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z < ⊤ := by
  have hfin := bpz_singular_moment_lt_top (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hχ hq1 hz0 hz1
  have hkm := measurable_bpzSoftWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  have hgm : Measurable fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x :=
    (measurable_const.add ((measurable_id.sub measurable_const).norm.pow_const _)).mul hkm
  have hmeas : AEMeasurable (fun ω => bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ^ (-q) *
      ∫⁻ x, ENNReal.ofReal ((1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x)
        ∂M ω) P :=
    ((gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM _
      (ENNReal.measurable_ofReal.comp hkm)).pow_const _).mul
      (gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM _ (ENNReal.measurable_ofReal.comp hgm))
  filter_upwards [(ae_lt_top' hmeas hfin.ne), bpzMass_pos_ae P X hX hγ hγ2 M hM 0 le_rfl zero_le_one z,
    bpzMass_lt_top_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ 0 z hz0 hz1] with ω h1 h2 h3
  refine ⟨⟨hgm.aestronglyMeasurable, ?_⟩, h2, h3⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => mul_nonneg (by positivity)
    (bpzSoftWeight_nonneg 0 z x))]
  have hpos : bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z ^ (-q) ≠ 0 :=
    (ENNReal.rpow_pos h2 h3.ne).ne'
  by_contra hinf
  rw [not_lt, top_le_iff] at hinf
  rw [hinf, ENNReal.mul_top hpos] at h1
  exact lt_irrefl _ h1

/-- The dominating function `I^{-q} ∫ (1 + |x − z|^{-2}) k dM` is integrable. -/
theorem bpz_singular_dom_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {q : ℝ} (hq1 : 1 ≤ q) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) :
    Integrable (fun ω => (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-q) *
      ∫ x, (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) P := by
  have hkm := measurable_bpzSoftWeight (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z
  refine ⟨((((measurable_integral_measure hkm).comp hMm).pow_const _).mul ((measurable_integral_measure ((measurable_const.add ((measurable_id.sub measurable_const).norm.pow_const _)).mul hkm)).comp hMm)).aestronglyMeasurable, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal ?_).mpr (lt_of_le_of_lt (le_of_eq ?_) (bpz_singular_moment_lt_top (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hχ hq1 hz0 hz1))
  · filter_upwards with ω
    exact mul_nonneg (Real.rpow_nonneg (integral_nonneg (bpzSoftWeight_nonneg 0 z)) _)
      (integral_nonneg fun x => mul_nonneg (by positivity) (bpzSoftWeight_nonneg 0 z x))
  · refine lintegral_congr_ae ?_
    filter_upwards [bpz_singular_integrable_ae (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M
      hM hχ hα₁ hα₂ hα₃ hq1 hz0 hz1] with ω ⟨hg, hpos, hfin'⟩
    have hIpos := ENNReal.toReal_pos hpos.ne' hfin'.ne
    conv_lhs => arg 1; arg 1; arg 1; equals (bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z).toReal =>
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
        bpzSoftWeight_nonneg 0 z x) hkm.aestronglyMeasurable]
      rfl
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hIpos.le _), ← ENNReal.ofReal_rpow_of_pos hIpos,
      ENNReal.ofReal_toReal hfin'.ne, ofReal_integral_eq_lintegral_ofReal hg
      (Eventually.of_forall fun x => mul_nonneg (by positivity) (bpzSoftWeight_nonneg 0 z x))]

theorem bpz_ae_regular {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (z : ℂ) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂M ω, x ∈ bpzRegular z := by
  filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z] with ω h0 h1 hz
  have h : ∀ c : ℂ, M ω {c} = 0 → ∀ᵐ x ∂M ω, x ≠ c := fun c hc => by
    rw [ae_iff]; simpa using hc
  filter_upwards [h 0 h0, h 1 h1, h z hz] with x a b c
  exact ⟨a, b, c⟩

/-- The right side of the Ward identity converges along the test functions. -/
theorem bpz_ward_rhs_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {q : ℝ} (hq1 : 1 ≤ q)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) {φ : ℂ → ℝ} {φn : ℕ → ℂ → ℝ}
    (hφnm : ∀ n, Measurable (φn n)) (hφm : Measurable φ)
    (hval : ∀ x ∈ bpzRegular z, ∀ᶠ n in atTop, φn n x = φ x) (v : ℂ) {A : ℝ} (hA0 : 0 ≤ A)
    (hb3 : ∀ n, ∀ x ∈ bpzRegular z, ∀ y ∈ bpzRegular z,
      |(φn n x - φn n y) * bpzKern v (x - y)| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ))) :
    Tendsto (fun n => ∫ ω, q * ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-q - 1) *
        (γ ^ 2 * ∫ x, ∫ y, (φn n x - φn n y) * (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x *
          bpzSoftWeight γ χ α₁ α₂ α₃ 0 z y) * bpzKern v (x - y) / 2 ∂M ω ∂M ω)) ∂P) atTop
      (𝓝 (∫ ω, q * ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-q - 1) *
        (γ ^ 2 * ∫ x, ∫ y, (φ x - φ y) * (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x *
          bpzSoftWeight γ χ α₁ α₂ α₃ 0 z y) * bpzKern v (x - y) / 2 ∂M ω ∂M ω)) ∂P)) := by
  have : IsProbabilityMeasure P := hX.1
  set k : ℂ → ℝ := bpzSoftWeight γ χ α₁ α₂ α₃ 0 z with hkdef
  set g : ℂ → ℝ := fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x with hgdef
  have hkm : Measurable k := measurable_bpzSoftWeight 0 z
  have hk0 : ∀ x, 0 ≤ k x := bpzSoftWeight_nonneg 0 z
  have hq0 : 0 ≤ q := by linarith
  set H : (ℂ → ℝ) → ℂ → ℂ → ℝ := fun f x y =>
    (f x - f y) * (k x * k y) * bpzKern v (x - y) / 2 with hHdef
  have hHm : ∀ f : ℂ → ℝ, Measurable f → Measurable (Function.uncurry (H f)) := fun f hf =>
    ((((hf.comp measurable_fst).sub (hf.comp measurable_snd)).mul
      ((hkm.comp measurable_fst).mul (hkm.comp measurable_snd))).mul
        ((measurable_bpzKern v).comp (measurable_fst.sub measurable_snd))).div_const _
  have hgood := bpz_singular_integrable_ae (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hχ hα₁ hα₂ hα₃ hq1 hz0 hz1
  have hreg := bpz_ae_regular P X hX hγ hγ2 M hM z
  have hdom := bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M
    hM hMm hχ hα₁ hα₂ hα₃ hq1 hz0 hz1
  -- the pointwise bound on the regular region
  have hHb : ∀ n x y, x ∈ bpzRegular z → y ∈ bpzRegular z →
      |H (φn n) x y| ≤ A / 2 * (g x * k y + k x * g y) := by
    intro n x y hx hy
    have hb := hb3 n x hx y hy
    have hkk : 0 ≤ k x * k y := mul_nonneg (hk0 x) (hk0 y)
    simp only [hHdef, hgdef]
    rw [abs_div, abs_two]
    conv_lhs => lhs; rhs; equals ((φn n x - φn n y) * bpzKern v (x - y)) * (k x * k y) => ring
    rw [abs_mul, abs_of_nonneg hkk]
    have h1 : 0 ≤ ‖x - z‖ ^ (-2 : ℝ) := by positivity
    have h2 : 0 ≤ ‖y - z‖ ^ (-2 : ℝ) := by positivity
    trans A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ)) * (k x * k y) / 2
    · gcongr
    linarith only [mul_nonneg hA0 hkk]
  -- the inner limit, for good samples
  have hinner : ∀ᵐ ω ∂P, Tendsto (fun n => ∫ x, ∫ y, H (φn n) x y ∂M ω ∂M ω) atTop
      (𝓝 (∫ x, ∫ y, H φ x y ∂M ω ∂M ω)) := by
    filter_upwards [hgood, hreg] with ω hgω hω
    obtain ⟨hgi, -, -⟩ := hgω
    have := hM.1 ω
    have hki : Integrable k (M ω) := hgi.mono' hkm.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hk0 x)]
        have : 0 ≤ ‖x - z‖ ^ (-2 : ℝ) := by positivity
        linarith only [mul_nonneg this (hk0 x)])
    have hbi : Integrable (fun p => A / 2 * (g p.1 * k p.2 + k p.1 * g p.2))
        ((M ω).prod (M ω)) := ((hgi.mul_prod hki).add (hki.mul_prod hgi)).const_mul _
    have hreg2 : ∀ᵐ p ∂(M ω).prod (M ω), p.1 ∈ bpzRegular z ∧ p.2 ∈ bpzRegular z := by
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := M ω) (ν := M ω)).ae hω
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := M ω) (ν := M ω)).ae hω
      filter_upwards [h1, h2] with p hp1 hp2
      exact ⟨hp1, hp2⟩
    have hint : ∀ f : ℂ → ℝ, Measurable f → (∀ x y, x ∈ bpzRegular z → y ∈ bpzRegular z →
        |H f x y| ≤ A / 2 * (g x * k y + k x * g y)) →
        Integrable (fun p => H f p.1 p.2) ((M ω).prod (M ω)) := fun f hf hfb =>
      hbi.mono' (hHm f hf).aestronglyMeasurable (by
        filter_upwards [hreg2] with p hp
        exact hfb _ _ hp.1 hp.2)
    have hHφb : ∀ x y, x ∈ bpzRegular z → y ∈ bpzRegular z →
        |H φ x y| ≤ A / 2 * (g x * k y + k x * g y) := by
      intro x y hx hy
      obtain ⟨n, hn⟩ := ((hval x hx).and (hval y hy)).exists
      have := hHb n x y hx hy
      simp only [hHdef] at this ⊢
      rwa [hn.1, hn.2] at this
    rw [← integral_prod (fun p : ℂ × ℂ => H φ p.1 p.2) (hint φ hφm hHφb)]
    simp_rw [fun n =>
      (integral_prod _ (hint (φn n) (hφnm n) (hHb n))).symm]
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (hHm (φn n) (hφnm n)).aestronglyMeasurable) hbi (fun n => ?_) ?_
    · filter_upwards [hreg2] with p hp
      exact hHb n _ _ hp.1 hp.2
    · filter_upwards [hreg2] with p hp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hval _ hp.1, hval _ hp.2] with n h1 h2
      grind
  -- the outer limit
  refine tendsto_integral_of_dominated_convergence
    (fun ω => q * γ ^ 2 * A * ((∫ x, k x ∂M ω) ^ (-q) * ∫ x, g x ∂M ω)) (fun n => ?_)
    (hdom.const_mul _) (fun n => ?_) ?_
  · exact (measurable_const.mul ((((measurable_integral_measure hkm).comp hMm).pow_const _).mul
      (measurable_const.mul (bpz_measurable_double_integral hMm hM.1 hMm hM.1 _
        (hHm (φn n) (hφnm n)))))).aestronglyMeasurable
  · filter_upwards [hgood, hreg] with ω hgω hω
    obtain ⟨hgi, hpos, hfin⟩ := hgω
    have := hM.1 ω
    have hki : Integrable k (M ω) := hgi.mono' hkm.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hk0 x)]
        have : 0 ≤ ‖x - z‖ ^ (-2 : ℝ) := by positivity
        linarith only [mul_nonneg this (hk0 x)])
    set I : ℝ := ∫ x, k x ∂M ω with hI
    set G : ℝ := ∫ x, g x ∂M ω with hG
    have hIpos : 0 < I := by
      rw [hI, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hk0)
        hkm.aestronglyMeasurable]
      exact ENNReal.toReal_pos hpos.ne' hfin.ne
    have hG0 : 0 ≤ G := integral_nonneg fun x => mul_nonneg (by positivity) (hk0 x)
    have hreg2 : ∀ᵐ p ∂(M ω).prod (M ω), p.1 ∈ bpzRegular z ∧ p.2 ∈ bpzRegular z := by
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := M ω) (ν := M ω)).ae hω
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := M ω) (ν := M ω)).ae hω
      filter_upwards [h1, h2] with p hp1 hp2
      exact ⟨hp1, hp2⟩
    have hbi : Integrable (fun p => A / 2 * (g p.1 * k p.2 + k p.1 * g p.2))
        ((M ω).prod (M ω)) := ((hgi.mul_prod hki).add (hki.mul_prod hgi)).const_mul _
    have hdbl : |∫ x, ∫ y, H (φn n) x y ∂M ω ∂M ω| ≤ A * (G * I) := by
      have hHi : Integrable (fun p => H (φn n) p.1 p.2) ((M ω).prod (M ω)) :=
        hbi.mono' (hHm _ (hφnm n)).aestronglyMeasurable (by
          filter_upwards [hreg2] with p hp
          exact hHb n _ _ hp.1 hp.2)
      rw [← integral_prod _ hHi, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hbi (by
        filter_upwards [hreg2] with p hp
        exact hHb n _ _ hp.1 hp.2)).trans (le_of_eq ?_)
      rw [integral_const_mul, integral_add (hgi.mul_prod hki) (hki.mul_prod hgi),
        integral_prod_mul (f := g) (g := k), integral_prod_mul (f := k) (g := g)]
      ring
    have hIq : 0 ≤ I ^ (-q - 1) := Real.rpow_nonneg hIpos.le _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hIq,
      abs_of_nonneg (sq_nonneg γ)]
    refine le_of_le_of_eq (b := q * (I ^ (-q - 1) * (γ ^ 2 * (A * (G * I))))) ?_ ?_
    · gcongr
    trans q * γ ^ 2 * A * ((I ^ (-q - 1) * I) * G)
    · ring
    rw [← Real.rpow_add_one hIpos.ne']; ring_nf
  · filter_upwards [hinner] with ω hω
    exact ((hω.const_mul (γ ^ 2)).const_mul _).const_mul q

/-- **Extension of the four-point Ward identity to limits of test functions.** -/
theorem bpz_fourPoint_ward_extend {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 0 ≤ fourPointSExp γ (-χ) α₁ α₂ α₃)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) {φ : ℂ → ℝ} {φn : ℕ → ℂ → ℝ}
    (hφn : ∀ n, ContDiff ℝ 1 (φn n)) (hφnc : ∀ n, HasCompactSupport (φn n))
    (hφnU : ∀ n, tsupport (φn n) ⊆ bpzRegular z)
    (hφm : Measurable φ) (hloc : ∀ x ∈ bpzRegular z, ∀ᶠ n in atTop, φn n =ᶠ[𝓝 x] φ) (v : ℂ)
    {A : ℝ} (hb1 : ∀ n, ∀ x ∈ bpzRegular z,
      |fderiv ℝ (fun x => φn n x * bpzTildeWeight γ χ α₁ α₂ z x) x v| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ)) * bpzTildeWeight γ χ α₁ α₂ z x)
    (hb3 : ∀ n, ∀ x ∈ bpzRegular z, ∀ y ∈ bpzRegular z,
      |(φn n x - φn n y) * bpzKern v (x - y)| ≤
        A * (1 + ‖x - z‖ ^ (-2 : ℝ) + ‖y - z‖ ^ (-2 : ℝ))) :
    ∫ ω, (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-(fourPointSExp γ (-χ) α₁ α₂ α₃ + 1)) *
        ∫ x, fderiv ℝ (fun x => φ x * bpzTildeWeight γ χ α₁ α₂ z x) x v *
          normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) ∂M ω ∂P =
      ∫ ω, (fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) *
        ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^
          (-(fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) - 1) *
        (γ ^ 2 * ∫ x, ∫ y, (φ x - φ y) * (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x *
          bpzSoftWeight γ χ α₁ α₂ α₃ 0 z y) * bpzKern v (x - y) / 2 ∂M ω ∂M ω)) ∂P := by
  have : IsProbabilityMeasure P := hX.1
  set q : ℝ := fourPointSExp γ (-χ) α₁ α₂ α₃ + 1 with hqdef
  have hq1 : 1 ≤ q := by linarith
  set k : ℂ → ℝ := bpzSoftWeight γ χ α₁ α₂ α₃ 0 z with hkdef
  set kt : ℂ → ℝ := bpzTildeWeight γ χ α₁ α₂ z with hktdef
  set ex : ℂ → ℝ := (normPlus · ^ (γ * (α₁ + α₂ + α₃ - χ))) with hexdef
  set g : ℂ → ℝ := fun x => (1 + ‖x - z‖ ^ (-2 : ℝ)) * k x with hgdef
  have hkm : Measurable k := measurable_bpzSoftWeight 0 z
  have hk0 : ∀ x, 0 ≤ k x := bpzSoftWeight_nonneg 0 z
  have hkkt : ∀ x, k x = kt x * ex x := bpzSoftWeight_zero_eq z
  have hA0 : 0 ≤ A := by
    have := hb3 0 (‖z‖ + 2 : ℝ) ?_ (‖z‖ + 2 : ℝ) ?_
    · simp only [sub_self, zero_mul, abs_zero] at this
      by_contra hneg
      push Not at hneg
      have hpos : 0 < 1 + ‖((‖z‖ + 2 : ℝ) : ℂ) - z‖ ^ (-2 : ℝ) +
          ‖((‖z‖ + 2 : ℝ) : ℂ) - z‖ ^ (-2 : ℝ) := by positivity
      linarith only [this, mul_neg_of_neg_of_pos hneg hpos]
    all_goals
      have hn : ‖((‖z‖ + 2 : ℝ) : ℂ)‖ = ‖z‖ + 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := congrArg norm h; rw [hn, norm_zero] at this; linarith [norm_nonneg z]
      · have := congrArg norm h; rw [hn, norm_one] at this; linarith [norm_nonneg z]
      · have := congrArg norm h; linarith
  -- the identity at each stage
  -- the good event
  have hgood := bpz_singular_integrable_ae (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM
    hχ hα₁ hα₂ hα₃ hq1 hz0 hz1
  have hreg := bpz_ae_regular P X hX hγ hγ2 M hM z
  -- pointwise identification of the derivatives
  have hfd : ∀ x ∈ bpzRegular z, ∀ᶠ n in atTop,
      fderiv ℝ (fun x => φn n x * kt x) x v = fderiv ℝ (fun x => φ x * kt x) x v := by
    intro x hx
    filter_upwards [hloc x hx] with n hn
    have : (fun y => φn n y * kt y) =ᶠ[𝓝 x] fun y => φ y * kt y := by
      filter_upwards [hn] with y hy; rw [hy]
    rw [this.fderiv_eq]
  -- left side
  have hL : Tendsto (fun n => ∫ ω, (∫ x, k x ∂M ω) ^ (-q) *
      ∫ x, fderiv ℝ (fun x => φn n x * kt x) x v * ex x ∂M ω ∂P) atTop
      (𝓝 (∫ ω, (∫ x, k x ∂M ω) ^ (-q) *
        ∫ x, fderiv ℝ (fun x => φ x * kt x) x v * ex x ∂M ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => A * ((∫ x, k x ∂M ω) ^ (-q) *
      ∫ x, g x ∂M ω)) (fun n => ?_) ((bpz_singular_dom_integrable (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M
        hM hMm hχ hα₁ hα₂ hα₃ hq1 hz0 hz1).const_mul A) (fun n => ?_) ?_
    · exact (((measurable_integral_measure hkm).comp hMm).pow_const _ |>.mul
        ((measurable_integral_measure ((measurable_fderiv_apply_const ℝ _ v).mul
          (bpz_measurable_normPlus.pow_const _))).comp hMm)).aestronglyMeasurable
    · filter_upwards [hgood, hreg] with ω hgω hω
      obtain ⟨hgi, -, -⟩ := hgω
      have hI0 : 0 ≤ (∫ x, k x ∂M ω) ^ (-q) :=
        Real.rpow_nonneg (integral_nonneg hk0) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hI0, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hI0
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hgi.const_mul A) ?_
      filter_upwards [hω] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (bpz_normPlus_pos x).le _)]
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (hb1 n x hx) (Real.rpow_nonneg (bpz_normPlus_pos x).le _)) ?_
      simp only [hgdef, hkkt]; ring
    · filter_upwards [hgood, hreg] with ω hgω hω
      obtain ⟨hgi, -, -⟩ := hgω
      refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun x => A * g x)
        (fun n => ((measurable_fderiv_apply_const ℝ _ v).mul
          (bpz_measurable_normPlus.pow_const _)).aestronglyMeasurable) (hgi.const_mul A)
        (fun n => ?_) ?_)
      · filter_upwards [hω] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (bpz_normPlus_pos x).le _)]
        refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (hb1 n x hx)
          (Real.rpow_nonneg (bpz_normPlus_pos x).le _)) ?_
        simp only [hgdef, hkkt]; ring
      · filter_upwards [hω] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hfd x hx] with n hn
        rw [hn]
  have hR := bpz_ward_rhs_tendsto (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) P X hX hγ hγ2 M hM hMm hχ
    hα₁ hα₂ hα₃ hq1 hz0 hz1 (fun n => (hφn n).continuous.measurable) hφm (fun x hx =>
      (hloc x hx).mono fun n hn => hn.eq_of_nhds) v hA0 hb3
  exact tendsto_nhds_unique (hL.congr fun n => (fun n => bpz_fourPoint_ward (α₃ := α₃) P X hX hγ hγ2 M hM hMm hχ hα₁ hα₂ hα₃ hs
    hz0 hz1 (hφn n) (hφnc n) (hφnU n) v) n) hR

end DOZZ.Proofs

end

section

/-! # Near-root contributions to the softened four-point moments

Near a regular root `z₀`, the base factor of the four-point weight is bounded. For roots `z` within
`r/2` of `z₀` and any softening `0 ≤ ε ≤ 1`, the rooted bound shows that
`E[I_ε(z)^{-p} ∫_{|x - z₀| < r} base(x) |x - z|^β dM(x)]` is at most a constant times
`r^{β + 2}/(β + 2)` for every `β > -2`, uniformly in `z` and `ε`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The base factor restricted to the disk of radius `r` around `z₀`. -/
def bpzNearWeight (γ χ α₁ α₂ α₃ : ℝ) (z₀ : ℂ) (r : ℝ) (x : ℂ) : ℝ :=
  if ‖x - z₀‖ < r then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0

theorem measurable_bpzNearWeight (z₀ : ℂ) (r : ℝ) :
    Measurable (bpzNearWeight γ χ α₁ α₂ α₃ z₀ r) := by
  exact Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const).norm
    measurable_const) measurable_bpzBaseWeight measurable_const

/-- **Near-root expectation bound**, uniform in the root and the softening. -/
theorem bpz_near_expect_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) {p : ℝ} (hp : 0 ≤ p) {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ z : ℂ,
      ‖z - z₀‖ ≤ r / 2 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ β : ℝ, -2 < β →
        ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ ε (M ω) z ^ (-p) *
            ∫⁻ x, ENNReal.ofReal (bpzNearWeight γ χ α₁ α₂ α₃ z₀ r x * ‖x - z‖ ^ β) ∂M ω ∂P ≤
          ENNReal.ofReal (C * (2 * Real.pi * (2 * r) ^ (β + 2) / (β + 2))) := by
  obtain ⟨r₁, hr₁, CB, hCB0, hCB⟩ := bpz_base_bdd_near (γ := γ) (χ := χ) (α₁ := α₁)
    (α₂ := α₂) (α₃ := α₃) hz0 hz1
  obtain ⟨Cn, hCn0, hCn⟩ := bpz_near_root_bound (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃)
    P X hX hγ hγ2 M hM (R := ‖z₀‖ + r₁) (by positivity) hp
  refine ⟨r₁, hr₁, Cn * CB, by positivity, fun r hr hrr₁ z hz ε hε0 hε1 β hβ => ?_⟩
  set f : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (bpzNearWeight γ χ α₁ α₂ α₃ z₀ r x * ‖x - z‖ ^ β)
    with hf
  refine (hCn z (by
    have := norm_le_norm_add_norm_sub' z z₀
    linarith) ε hε0 hε1 f (ENNReal.measurable_ofReal.comp
    ((measurable_bpzNearWeight z₀ r).mul ((measurable_id.sub measurable_const).norm.pow_const _)))).trans ?_
  -- the Lebesgue integral
  trans ENNReal.ofReal Cn * (ENNReal.ofReal CB *
    ∫⁻ x in Metric.ball z (2 * r), ENNReal.ofReal (‖x - z‖ ^ β))
  · refine le_of_le_of_eq (b := ENNReal.ofReal Cn * ∫⁻ x, (Metric.ball z (2 * r)).indicator
      (fun x => ENNReal.ofReal (CB * ‖x - z‖ ^ β)) x ∂volume) ?_ ?_
    · refine mul_le_mul_right (lintegral_mono ?_) _
      intro x
      by_cases hx : ‖x - z₀‖ < r
      · rw [Set.indicator_of_mem (by
          rw [Metric.mem_ball, dist_eq_norm]
          have := norm_sub_le_norm_sub_add_norm_sub x z₀ z
          rw [norm_sub_rev z₀ z] at this
          linarith), hf]
        apply ENNReal.ofReal_le_ofReal
        unfold bpzNearWeight
        rw [ite_eq_left hx]
        have hxB : x ∈ Metric.closedBall z₀ r₁ := by
          rw [Metric.mem_closedBall, dist_eq_norm]; linarith
        bound
      · have h0 : f x = 0 := by
          simp [hf, bpzNearWeight, hx, ↓reduceIte, zero_mul, ENNReal.ofReal_zero]
        exact h0 ▸ zero_le
    rw [lintegral_indicator measurableSet_ball]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    rw [ENNReal.ofReal_mul hCB0]
  refine le_of_le_of_eq (b := ENNReal.ofReal Cn * (ENNReal.ofReal CB *
    ENNReal.ofReal (2 * Real.pi * (2 * r) ^ (β + 2) / (β + 2)))) ?_ ?_
  · gcongr
    exact bpz_lintegral_ball_rpow_le hβ (by positivity) z
  rw [← ENNReal.ofReal_mul hCB0, ← ENNReal.ofReal_mul hCn0]
  congr 1
  ring

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Approximation of expectations and real forms of the near-root bounds

An abstract approximation lemma: expectations converge if, for every tolerance, the integrands are
`L¹`-close to integrands whose expectations converge. The near-root bounds of `SoftNear` are
converted to bounds on real expectations `E[I^{-p} ∫ w |x − z|^β dM]`, where `I` is the softened
four-point mass as a real number. -/

/-- Expectations converge if the integrands are uniformly `L¹`-approximated by integrands whose
expectations converge. -/
theorem bpz_tendsto_integral_of_approx {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {F : ℕ → Ω → E} {F₀ : Ω → E}
    (h : ∀ η : ℝ, 0 < η → ∃ (G : ℕ → Ω → E) (G₀ : Ω → E),
      Tendsto (fun n => ∫ ω, G n ω ∂P) atTop (𝓝 (∫ ω, G₀ ω ∂P)) ∧
      (∀ᶠ n in atTop, Integrable (F n) P ∧ Integrable (G n) P ∧
        ∫ ω, ‖F n ω - G n ω‖ ∂P ≤ η) ∧
      Integrable F₀ P ∧ Integrable G₀ P ∧ ∫ ω, ‖F₀ ω - G₀ ω‖ ∂P ≤ η) :
    Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 (∫ ω, F₀ ω ∂P)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨G, G₀, hG, hev, hF₀, hG₀, h₀⟩ := h (δ / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hG) (δ / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hev.exists_forall_of_atTop
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  obtain ⟨hFn, hGn, hn₂⟩ := hN₂ n (le_trans (le_max_right _ _) hn)
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  rw [dist_eq_norm] at h1 ⊢
  have e1 := (integral_sub hFn hGn).symm ▸ (norm_integral_le_integral_norm _).trans hn₂
  have e2 : ‖∫ ω, G₀ ω ∂P - ∫ ω, F₀ ω ∂P‖ ≤ δ / 4 := by
    rw [← integral_sub hG₀ hF₀, ← norm_neg, ← integral_neg]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq_of_le ?_ h₀)
    congr 1; funext ω; rw [neg_sub]
  refine lt_of_le_of_lt (b := ‖∫ ω, F n ω ∂P - ∫ ω, G n ω ∂P‖ + ‖∫ ω, G n ω ∂P - ∫ ω, G₀ ω ∂P‖ +
    ‖∫ ω, G₀ ω ∂P - ∫ ω, F₀ ω ∂P‖) ?_ ?_
  · refine le_of_eq_of_le ?_ norm_add₃_le
    congr 1; abel
  refine lt_of_lt_of_eq (b := δ / 4 + δ / 4 + δ / 4 + δ / 4) ?_ ?_
  · linarith
  ring

end DOZZ.Proofs

section

/-! # Real forms of rooted bounds for the softened four-point mass

`bpzSoftI ε m z` is the softened four-point mass `∫ (|x - z|² + ε²)^{γχ/2} base(x) dm(x)` as a real
number. A bound on the lintegral `E[bpzMass^{-p} ∫⁻ f dM]` gives integrability and the same bound
for the real expectation `E[I^{-p} ∫ f dM]`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The softened four-point mass as a real number. -/
def bpzSoftI (γ χ α₁ α₂ α₃ ε : ℝ) (m : Measure ℂ) (z : ℂ) : ℝ :=
  bpzSoftMassReal (γ * χ / 2) ε (bpzBaseWeight γ χ α₁ α₂ α₃) m z

theorem bpzSoftI_eq_integral (ε : ℝ) (m : Measure ℂ) (z : ℂ) :
    bpzSoftI γ χ α₁ α₂ α₃ ε m z = ∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ ε z x ∂m := rfl

theorem bpzSoftI_eq_toReal (ε : ℝ) (m : Measure ℂ) (z : ℂ) :
    bpzSoftI γ χ α₁ α₂ α₃ ε m z = (bpzMass γ χ α₁ α₂ α₃ ε m z).toReal := by
  rw [bpzSoftI_eq_integral, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => bpzSoftWeight_nonneg ε z x)
    (measurable_bpzSoftWeight ε z).aestronglyMeasurable]
  rfl

theorem bpzSoftI_nonneg (ε : ℝ) (m : Measure ℂ) (z : ℂ) : 0 ≤ bpzSoftI γ χ α₁ α₂ α₃ ε m z := by
  rw [bpzSoftI_eq_toReal]; exact ENNReal.toReal_nonneg

/-- A lintegral bound on `E[bpzMass^{-p} ∫⁻ f dM]` gives the real bound. -/
theorem bpz_real_bound_of_lintegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) {p : ℝ} {f : ℂ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ ε (M ω) z ^ (-p) *
      ∫⁻ x, ENNReal.ofReal (f x) ∂M ω ∂P ≤ ENNReal.ofReal B) :
    Integrable (fun ω => bpzSoftI γ χ α₁ α₂ α₃ ε (M ω) z ^ (-p) * ∫ x, f x ∂M ω) P ∧
      ∫ ω, bpzSoftI γ χ α₁ α₂ α₃ ε (M ω) z ^ (-p) * ∫ x, f x ∂M ω ∂P ≤ B ∧
      ∀ᵐ ω ∂P, Integrable f (M ω) := by
  have hIm : Measurable fun ω => bpzSoftI γ χ α₁ α₂ α₃ ε (M ω) z :=
    (measurable_integral_measure (measurable_bpzSoftWeight ε z)).comp hMm
  have hJm : Measurable fun ω => ∫ x, f x ∂M ω := (measurable_integral_measure hf).comp hMm
  have hmeasL : AEMeasurable (fun ω => bpzMass γ χ α₁ α₂ α₃ ε (M ω) z ^ (-p) *
      ∫⁻ x, ENNReal.ofReal (f x) ∂M ω) P :=
    ((gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM _
      (ENNReal.measurable_ofReal.comp (measurable_bpzSoftWeight ε z))).pow_const _).mul
      (gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM _ (ENNReal.measurable_ofReal.comp hf))
  have hfinL := ae_lt_top' hmeasL (lt_of_le_of_lt hB ENNReal.ofReal_lt_top).ne
  have hgood : ∀ᵐ ω ∂P, Integrable f (M ω) ∧
      ENNReal.ofReal (bpzSoftI γ χ α₁ α₂ α₃ ε (M ω) z ^ (-p) * ∫ x, f x ∂M ω) =
        bpzMass γ χ α₁ α₂ α₃ ε (M ω) z ^ (-p) * ∫⁻ x, ENNReal.ofReal (f x) ∂M ω := by
    filter_upwards [hfinL, bpzMass_pos_ae P X hX hγ hγ2 M hM ε hε0 hε1 z,
      bpzMass_lt_top_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ ε z hz0 hz1] with ω h1 h2 h3
    have hJfin : ∫⁻ x, ENNReal.ofReal (f x) ∂M ω < ⊤ := by
      by_contra hinf
      rw [not_lt, top_le_iff] at hinf
      rw [hinf, ENNReal.mul_top (ENNReal.rpow_pos h2 h3.ne).ne'] at h1
      exact lt_irrefl _ h1
    have hfi : Integrable f (M ω) := ⟨hf.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)]; exact hJfin⟩
    refine ⟨hfi, ?_⟩
    have hIpos : 0 < bpzSoftI γ χ α₁ α₂ α₃ ε (M ω) z := by
      rw [bpzSoftI_eq_toReal]; exact ENNReal.toReal_pos h2.ne' h3.ne
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hIpos.le _), ← ENNReal.ofReal_rpow_of_pos hIpos,
      bpzSoftI_eq_toReal, ENNReal.ofReal_toReal h3.ne,
      ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf0)]
  have hnn : ∀ ω, 0 ≤ bpzSoftI γ χ α₁ α₂ α₃ ε (M ω) z ^ (-p) * ∫ x, f x ∂M ω := fun ω =>
    mul_nonneg (Real.rpow_nonneg (bpzSoftI_nonneg ε _ z) _) (integral_nonneg hf0)
  have hlin : ∫⁻ ω, ENNReal.ofReal (bpzSoftI γ χ α₁ α₂ α₃ ε (M ω) z ^ (-p) *
      ∫ x, f x ∂M ω) ∂P ≤ ENNReal.ofReal B := by
    refine le_of_eq_of_le (lintegral_congr_ae ?_) hB
    filter_upwards [hgood] with ω hω
    exact hω.2
  have hint : Integrable (fun ω => bpzSoftI γ χ α₁ α₂ α₃ ε (M ω) z ^ (-p) * ∫ x, f x ∂M ω) P :=
    ⟨((hIm.pow_const _).mul hJm).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)).mpr
        (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_, hgood.mono fun ω h => h.1⟩
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hint.1 ▸ ENNReal.toReal_le_of_le_ofReal hB0 hlin

end DOZZ.Proofs

end

section

/-! # Pathwise bounds for the near-root parts of the derivative masses

For a measure without an atom at the root `z`, the near-root parts of the first and second
derivative masses are bounded by integrals of `|x - z|^{2a-1}` and `|x - z|^{2a-2}` against the
near weight, and the square of the first is bounded, by Cauchy–Schwarz, by the product of the
integrals of `|x - z|^{2a}` and `|x - z|^{2a-2}`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

/-- The near part of the first derivative mass, bounded pathwise. -/
theorem norm_bpzSoftMassDeriv_le_near {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z : ℂ} (hz : m {z} = 0)
    (hint : Integrable (fun x => w x * ‖x - z‖ ^ (2 * a - 1)) m) :
    ‖bpzSoftMassDeriv a ε w m z‖ ≤ 2 * a * ∫ x, w x * ‖x - z‖ ^ (2 * a - 1) ∂m := by
  unfold bpzSoftMassDeriv
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) ?_
  have hae : ∀ᵐ x ∂m, x ≠ z := by rw [ae_iff]; simpa using hz
  filter_upwards [hae] with x hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (norm_bpzSoftDeriv_le_uniform ha ha1 hx) (hw0 x)) ?_
  ring

/-- The near part of the second derivative mass, bounded pathwise. -/
theorem norm_bpzSoftMassDeriv2_le_near {a ε : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : ℂ → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z : ℂ} (hz : m {z} = 0)
    (hint : Integrable (fun x => w x * ‖x - z‖ ^ (2 * a - 2)) m) :
    ‖bpzSoftMassDeriv2 a ε w m z‖ ≤
      (4 * a * (1 - a) + 2 * a) * ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m := by
  unfold bpzSoftMassDeriv2
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) ?_
  have hae : ∀ᵐ x ∂m, x ≠ z := by rw [ae_iff]; simpa using hz
  filter_upwards [hae] with x hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (norm_bpzSoftDeriv2_le_uniform ha ha1 hx) (hw0 x)) ?_
  ring

/-- Cauchy–Schwarz for the near weight: `(∫ w t^{2a-1})² ≤ (∫ w t^{2a})(∫ w t^{2a-2})`. -/
theorem bpz_near_cauchySchwarz {a : ℝ} {w : ℂ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    {m : Measure ℂ} {z : ℂ} (hz : m {z} = 0)
    (h0 : Integrable (fun x => w x * ‖x - z‖ ^ (2 * a)) m)
    (h2 : Integrable (fun x => w x * ‖x - z‖ ^ (2 * a - 2)) m) :
    (∫ x, w x * ‖x - z‖ ^ (2 * a - 1) ∂m) ^ 2 ≤
      (∫ x, w x * ‖x - z‖ ^ (2 * a) ∂m) * ∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m := by
  set f : ℂ → ℝ := fun x => Real.sqrt (w x * ‖x - z‖ ^ (2 * a)) with hf
  set g : ℂ → ℝ := fun x => Real.sqrt (w x * ‖x - z‖ ^ (2 * a - 2)) with hg
  have hae : ∀ᵐ x ∂m, x ≠ z := by rw [ae_iff]; simpa using hz
  have hfg : (fun x => w x * ‖x - z‖ ^ (2 * a - 1)) =ᵐ[m] fun x => f x * g x := by
    filter_upwards [hae] with x hx
    have hxz := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    rw [← Real.sqrt_mul (mul_nonneg (hw0 x) (Real.rpow_nonneg hxz.le _))]
    conv_rhs => rhs; equals (w x * ‖x - z‖ ^ (2 * a - 1)) ^ 2 =>
      rw [mul_pow, ← Real.rpow_natCast (‖x - z‖ ^ (2 * a - 1)), ← Real.rpow_mul hxz.le]
      conv_rhs => arg 2; arg 2; equals 2 * a + (2 * a - 2) => ring
      rw [Real.rpow_add hxz]
      ring
    rw [Real.sqrt_sq (mul_nonneg (hw0 x) (Real.rpow_nonneg hxz.le _))]
  have hf2 : ∀ x, f x ^ (2 : ℝ) = w x * ‖x - z‖ ^ (2 * a) := fun x => by
    rw [Real.rpow_two, Real.sq_sqrt (mul_nonneg (hw0 x) (Real.rpow_nonneg (norm_nonneg _) _))]
  have hg2 : ∀ x, g x ^ (2 : ℝ) = w x * ‖x - z‖ ^ (2 * a - 2) := fun x => by
    rw [Real.rpow_two, Real.sq_sqrt (mul_nonneg (hw0 x) (Real.rpow_nonneg (norm_nonneg _) _))]
  have hfL : MemLp f (ENNReal.ofReal 2) m := by
    conv => arg 2; norm_num
    refine (memLp_two_iff_integrable_sq (hw.mul ((measurable_id.sub measurable_const).norm.pow_const _)).sqrt.aestronglyMeasurable).mpr ?_
    have : (f · ^ 2) = fun x => w x * ‖x - z‖ ^ (2 * a) := by
      funext x; rw [← hf2, Real.rpow_two]
    exact this ▸ h0
  have hgL : MemLp g (ENNReal.ofReal 2) m := by
    conv => arg 2; norm_num
    refine (memLp_two_iff_integrable_sq (hw.mul ((measurable_id.sub measurable_const).norm.pow_const _)).sqrt.aestronglyMeasurable).mpr ?_
    have : (g · ^ 2) = fun x => w x * ‖x - z‖ ^ (2 * a - 2) := by
      funext x; rw [← hg2, Real.rpow_two]
    exact this ▸ h2
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (f := f) (g := g) Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => Real.sqrt_nonneg _)
    (Eventually.of_forall fun x => Real.sqrt_nonneg _) hfL hgL
  simp only [hf2, hg2] at hH
  rw [integral_congr_ae hfg]
  refine le_of_le_of_eq (b := ((∫ x, w x * ‖x - z‖ ^ (2 * a) ∂m) ^ (1 / 2 : ℝ) *
    (∫ x, w x * ‖x - z‖ ^ (2 * a - 2) ∂m) ^ (1 / 2 : ℝ)) ^ 2) ?_ ?_
  · gcongr
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul (integral_nonneg fun x => mul_nonneg (hw0 x) (Real.rpow_nonneg (norm_nonneg _) _)), ← Real.rpow_mul (integral_nonneg fun x => mul_nonneg (hw0 x) (Real.rpow_nonneg (norm_nonneg _) _))]
  norm_num

end DOZZ.Proofs

end

section

/-! # Measurability of the derivative masses in the measure

The Bochner integral of a strongly measurable function with values in a finite-dimensional real
space depends measurably on the measure: in coordinates it is the integral of real functions on
the measurable set of measures for which the function is integrable, and zero elsewhere. As a
consequence the softened mass and its first and second derivatives are strongly measurable
functions of a measurable random measure. -/

open MeasureTheory Filter Topology
open scoped _root_.ENNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

/-- Integrals of a strongly measurable function with values in a finite-dimensional space depend
measurably on the measure. -/
theorem bpz_stronglyMeasurable_integral_measure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : ℂ → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun m : Measure ℂ => ∫ x, f x ∂m) := by
  set A : Set (Measure ℂ) := {m | ∫⁻ x, ‖f x‖ₑ ∂m < ⊤} with hA
  let b := Module.finBasis ℝ E
  conv => rhs; equals fun m =>
    ∑ i, A.indicator (fun m => ∫ x, b.coord i (f x) ∂m) m • b i =>
    funext m
    by_cases hm : m ∈ A
    · conv_lhs => rw [← b.sum_repr (∫ x, f x ∂m)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem hm]
      congr 1
      have h := ContinuousLinearMap.integral_comp_comm
        (LinearMap.toContinuousLinearMap (b.coord i)) ⟨hf.aestronglyMeasurable, hm⟩
      simp only [LinearMap.coe_toContinuousLinearMap'] at h
      rw [h, Module.Basis.coord_apply]
    · rw [integral_undef (fun h => hm h.2)]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Set.indicator_of_notMem hm, zero_smul]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (((measurable_integral_measure ((LinearMap.continuous_of_finiteDimensional (b.coord i)).comp_stronglyMeasurable hf).measurable).indicator (measurableSet_lt (Measure.measurable_lintegral hf.enorm) measurable_const)).stronglyMeasurable).smul_const _

/-- The first derivative factor is strongly measurable in the integration variable. -/
theorem bpz_stronglyMeasurable_softDeriv (a ε : ℝ) (z : ℂ) {w : ℂ → ℝ} (hw : Measurable w) :
    StronglyMeasurable (fun x => w x • bpzSoftDeriv a ε x z) := by
  have hbase : Measurable (fun x => Complex.normSq (x - z) + ε ^ 2) := by fun_prop
  exact hw.stronglyMeasurable.smul (((hbase.pow_const (a - 1)).const_mul _).stronglyMeasurable.smul ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).stronglyMeasurable)

/-- The second derivative factor is strongly measurable in the integration variable. -/
theorem bpz_stronglyMeasurable_softDeriv2 (a ε : ℝ) (z : ℂ) {w : ℂ → ℝ} (hw : Measurable w) :
    StronglyMeasurable (fun x => w x • bpzSoftDeriv2 a ε x z) := by
  have hbase : Measurable (fun x => Complex.normSq (x - z) + ε ^ 2) := by fun_prop
  have hc2 : Measurable
      (fun x => 4 * a * (a - 1) * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 2)) :=
    (hbase.pow_const (a - 2)).const_mul _
  have hc1 : Measurable
      (fun x => 2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1)) :=
    (hbase.pow_const (a - 1)).const_mul _
  have hL : Continuous (fun x => innerSL ℝ (x - z)) :=
    (innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)
  exact hw.stronglyMeasurable.smul ((hc2.stronglyMeasurable.smul ((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] ℝ)).continuous₂.comp₂ hL hL).stronglyMeasurable).add
    (hc1.stronglyMeasurable.smul stronglyMeasurable_const))

/-- The softened mass is a measurable function of the measure. -/
theorem bpz_measurable_softMassReal (a ε : ℝ) {w : ℂ → ℝ} (hw : Measurable w) (z : ℂ) :
    Measurable (bpzSoftMassReal a ε w · z) :=
  measurable_integral_measure ((bpzSoft_measurable_rpow a ε z).mul hw)

/-- The first derivative mass is a strongly measurable function of the measure. -/
theorem bpz_stronglyMeasurable_softMassDeriv (a ε : ℝ) {w : ℂ → ℝ} (hw : Measurable w)
    (z : ℂ) : StronglyMeasurable (bpzSoftMassDeriv a ε w · z) :=
  bpz_stronglyMeasurable_integral_measure (bpz_stronglyMeasurable_softDeriv a ε z hw)

/-- The second derivative mass is a strongly measurable function of the measure. -/
theorem bpz_stronglyMeasurable_softMassDeriv2 (a ε : ℝ) {w : ℂ → ℝ} (hw : Measurable w)
    (z : ℂ) : StronglyMeasurable (bpzSoftMassDeriv2 a ε w · z) :=
  bpz_stronglyMeasurable_integral_measure (bpz_stronglyMeasurable_softDeriv2 a ε z hw)

end DOZZ.Proofs

end
