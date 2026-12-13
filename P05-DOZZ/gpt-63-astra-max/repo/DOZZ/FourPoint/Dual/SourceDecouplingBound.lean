/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Dual.MassComparison
public import DOZZ.FourPoint.Reflected.DecorrelationError

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! Compact spatial tests for the literal reflected kernel. -/

/-- The integration-point kernel is continuous away from its two singular roots; its moving
insertion has a nonnegative exponent and does not need to be excluded. -/
theorem dual_kernel_continuousOn (γ α₁ α₂ α₃ : ℝ) (z : ℂ) :
    ContinuousOn (dualFusionKernel γ α₁ α₂ α₃ z) ({0, 1})ᶜ := by
  intro x hx
  have hx0 : x ≠ 0 := fun h => hx (by simp [h])
  have hx1 : x ≠ 1 := fun h => hx (by simp [h])
  have h0 := norm_pos_iff.mpr hx0
  have h1 := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hplus : Continuous normPlus := by unfold normPlus; fun_prop
  have hpp : 0 < normPlus x := by unfold normPlus; positivity
  exact (((((continuous_id.sub continuous_const).norm.continuousAt).rpow_const
    (Or.inr (by positivity))).mul (hplus.continuousAt.rpow_const (Or.inl hpp.ne'))).div
    ((continuous_norm.continuousAt.rpow_const (Or.inl h0.ne')).mul (((continuous_id.sub continuous_const).norm.continuousAt).rpow_const (Or.inl h1.ne'))) (mul_ne_zero (Real.rpow_pos_of_pos h0 _).ne'
      (Real.rpow_pos_of_pos h1 _).ne')).continuousWithinAt

/-! The compact guard used in spatial cutoff removal has actual GMC inverse moments. -/

/-- A closed disk about three retains the same lower mass as the fixed exterior open disk. -/
theorem dual_spatial_guard_lower (γ α₁ α₂ α₃ : ℝ) (μ : Measure ℂ)
    (hγ : γ ≠ 0) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ENNReal.ofReal (2^(-∑ i : Fin 3, |γ*(![-2/γ, α₁, α₂]) i|)*
      4^(-|γ*α₃|))*μ (Metric.ball (3 : ℂ) (1/8)) ≤
      ∫⁻ x in Metric.closedBall (3 : ℂ) (1/8),
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ := by
  let D := Metric.closedBall (3 : ℂ) (1/8)
  have hn (y : ℂ) (hy : ‖y‖ ≤ 1) : y ∉ D := by
    intro hd
    have hh := norm_sub_norm_le (3 : ℂ) y
    conv at hh => lhs; lhs; norm_num
    rw [norm_sub_rev] at hh
    have hd' := hd
    simp [D, Metric.mem_closedBall, dist_eq_norm] at hd'
    linarith
  have ha (y : ℂ) (hy : ‖y‖ ≤ 1) : (μ.restrict D) {y} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton y),
      singleton_inter_of_notMem (hn y hy), measure_empty]
  have hl := coulombMass_fixed_disk_lower γ (μ.restrict D)
    (![-2/γ, α₁, α₂] : Fin 3 → ℝ) ![z, 0, 1] α₃ (by
      intro i
      fin_cases i
      · exact hz
      · simp
      · simp)
  rw [Measure.restrict_apply measurableSet_ball,
    inter_eq_left.mpr Metric.ball_subset_closedBall, ← dual_kernel_integral_eq_coulombMass γ α₁ α₂ α₃ hγ z (μ.restrict D)
      (ha z hz) (ha 0 (by simp)) (ha 1 (by simp))] at hl
  exact hl

/-- The compact guard inverse moment is finite for every nonnegative order, uniformly for
moving roots in the unit disk, directly from the ball moment bound. -/
theorem dual_spatial_guard_inverse_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ q : ℝ) (hq : 0 ≤ q)
    : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
    (∫⁻ ω, (∫⁻ x in Metric.closedBall 3 (1/8),
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ∂P) ≤ ENNReal.ofReal C := by
  let w := (2 : ℝ)^(-∑ i : Fin 3, |γ*(![-2/γ, α₁, α₂]) i|)*
    (4 : ℝ)^(-|γ*α₃|)
  have hw : 0 < w := by positivity
  obtain ⟨C, hC, hb⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ₂ M hM
    (-q) (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) {3} isCompact_singleton
  let Cguard := w^(-q)*(C*(1/8)^(γ*Q γ*(-q)-γ^2*(-q)^2/2))
  refine ⟨Cguard, (by positivity), ?_⟩
  intro z hz
  have hpoint (ω : Ω) :
      (∫⁻ x in Metric.closedBall 3 (1/8),
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ≤
      ENNReal.ofReal (w^(-q))*M ω (Metric.ball 3 (1/8))^(-q) := by
    have hanti : (∫⁻ x in Metric.closedBall 3 (1/8),
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ≤
        (ENNReal.ofReal w*M ω (Metric.ball 3 (1/8)))^(-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (dual_spatial_guard_lower γ α₁ α₂ α₃ _ hγ.ne' z hz) hq)
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
      let _ := hM.1 ω
      exact measure_ne_top _ _),
      ENNReal.ofReal_rpow_of_pos hw] at hanti
  refine le_trans (lintegral_mono hpoint) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_le_of_eq ?_ (ENNReal.ofReal_mul (Real.rpow_pos_of_pos hw _).le).symm
  exact mul_le_mul' le_rfl (hb 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2

/-- The compact guard inverse moment is finite for every nonnegative order, uniformly for
moving roots in the unit disk, directly from the ball moment bound. -/
theorem dual_spatial_guard_inverse_finite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ q : ℝ) (hq : 0 ≤ q)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∫⁻ ω, (∫⁻ x in Metric.closedBall 3 (1/8),
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-q) ∂P) < ⊤ := by
  obtain ⟨C, _, hb⟩ := dual_spatial_guard_inverse_uniform P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ q hq
  exact (hb z hz).trans_lt ENNReal.ofReal_lt_top

/-! Literal separated inner and outer regions for conditional lateral comparison. -/

/-- The full source comparison on the literal separated disk and exterior has an explicit
factor tending to one with their relative radius. -/
theorem dual_source_separated_regions_comparison
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r) (hr1 : r ≤ 1) (hsep : s/r ≤ 1/2)
    (q : ℝ) (hq : 0 < q) :
    ∃ N : Ω → Measure ℂ, Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧
      (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧
      N =ᵐ[P] (fun ω => (M ω).withDensity
        (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
      let J := fun U p => ∫⁻ x in U,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
          ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x) ∂N p.2
      let original := ∫⁻ ω,
        ((∫⁻ x in reflected_innerRegion s, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)+
         (∫⁻ x in reflected_outerRegion r, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω))^(-q) ∂P
      let copied := ∫⁻ p : TwoSidedPath × (Ω × Ω),
        (J (reflected_innerRegion s) (p.1, p.2.1)+J (reflected_outerRegion r) (p.1, p.2.2))^(-q) ∂(P.map (originRadialPath Xc)).prod (P.prod P)
      let m := ENNReal.ofReal (Real.exp (γ^2*(3*(s/r))/2*(q^2+q)))
      original ≤ m*copied ∧ copied ≤ m*original := by
  obtain ⟨N, hN, hi, hfin, heq, hNa, hwhole⟩ := reflected_copied_radial_plane_observable
    P X Xc hX hc hm hcont γ hγ hγ₂ M hM
  exact ⟨N, hN, hi, hfin, heq, separated_moments_on_carrier P X Xc hX hc hm hcont γ M N hN hfin hwhole hNa
    (dual_kernel_measurable γ α₁ α₂ α₃ z) (dual_kernel_nonneg γ α₁ α₂ α₃ z)
    (dual_kernel_continuousOn γ α₁ α₂ α₃ z) s r hs hr hr1 hsep q hq
    (dual_spatial_guard_inverse_finite P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ q hq.le z hz)⟩

/-! Quantitative real error from the two conditional lateral comparisons. -/

/-- Two multiplicative comparisons, with one bounded expectation, give a signed real error
linear in their small Gaussian correction exponent. Both expectations are proved finite. -/
theorem dual_lateral_comparison_real_bound (a b : ℝ≥0∞) (t C : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hC : 0 ≤ C) (ha : a ≤ ENNReal.ofReal C)
    (hab : a ≤ ENNReal.ofReal (Real.exp t)*b)
    (hba : b ≤ ENNReal.ofReal (Real.exp t)*a) :
    |a.toReal-b.toReal| ≤ (2*Real.exp 1*C)*t := by
  have haFin : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha
  have hbFin : b ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top haFin) hba
  have hxy : a.toReal ≤ Real.exp t*b.toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos t).le] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbFin) hab
  have hyx : b.toReal ≤ Real.exp t*a.toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos t).le] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top haFin) hba
  have hxC : a.toReal ≤ C := by
    simpa [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  have hm1 : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
  have hm : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht1
  have hd : Real.exp t-1 ≤ 2*t := by
    have hb := Real.abs_exp_sub_one_le (x := t) (by simpa [abs_of_nonneg ht] using ht1)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hm1), abs_of_nonneg ht] using hb
  have hd0 : 0 ≤ Real.exp t-1 := sub_nonneg.mpr hm1
  have hyC : b.toReal ≤ Real.exp t*C := hyx.trans (mul_le_mul_of_nonneg_left hxC (Real.exp_pos t).le)
  have hxMC : a.toReal ≤ Real.exp t*C := hxC.trans (le_mul_of_one_le_left hC hm1)
  have hleft : a.toReal-b.toReal ≤ (Real.exp t-1)*(Real.exp t*C) := by
    nlinarith
  have hright : b.toReal-a.toReal ≤ (Real.exp t-1)*(Real.exp t*C) := by
    nlinarith
  have hbd : (Real.exp t-1)*(Real.exp t*C) ≤ (2*Real.exp 1*C)*t := by
    refine le_of_le_of_eq (mul_le_mul hd (mul_le_mul_of_nonneg_right hm hC) (by positivity) (by positivity)) ?_
    ring
  grind

/-! A signed quantitative decoupling bound for the actual separated dual masses. -/

/-- The supplied dual mass on the two separated regions, averaged at inverse order `q`. -/
def dualSeparatedInverseMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ q : ℝ) (z : ℂ) (s r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ((∫⁻ x in reflected_innerRegion s,
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)+
    (∫⁻ x in reflected_outerRegion r,
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω))^(-q) ∂P

/-- The same separated observable with independent inner and outer lateral copies. -/
def dualCopiedSeparatedInverseMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (N : Ω → Measure ℂ)
    (γ α₁ α₂ α₃ q : ℝ) (z : ℂ) (s r : ℝ) : ℝ≥0∞ :=
  let J := fun U (a : TwoSidedPath) ω => ∫⁻ x in U,
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω
  ∫⁻ v : TwoSidedPath × (Ω × Ω),
    (J (reflected_innerRegion s) v.1 v.2.1+
      J (reflected_outerRegion r) v.1 v.2.2)^(-q)
      ∂(P.map (originRadialPath Xc)).prod (P.prod P)

/-- The actual signed decoupling error is uniformly at most a constant times the relative
radius. Finiteness of both expectations follows from the supplied GMC's fixed disk moments. -/
theorem dual_source_decoupling_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun v : Ω × (ℂ × ℝ) => Xc v.1 v.2.1 v.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun v : ℂ × ℝ => Xc ω v.1 v.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ q : ℝ) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ s r : ℝ,
      0 < s → 0 < r → r ≤ 1 → s/r ≤ 1/2 →
      (3*γ^2/2*(q^2+q))*(s/r) ≤ 1 →
      ∃ N : Ω → Measure ℂ, Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧
        (∀ ω K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → N ω K < ⊤) ∧
        N =ᵐ[P] (fun ω => (M ω).withDensity
          (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
        |(dualSeparatedInverseMoment P M γ α₁ α₂ α₃ q z s r).toReal-
          (dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ q z s r).toReal| ≤ C*(s/r) := by
  obtain ⟨C₀, hC₀, hguard⟩ := dual_spatial_guard_inverse_uniform P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ q hq.le
  let d := 3*γ^2/2*(q^2+q)
  have hd : 0 < d := by positivity
  refine ⟨(2*Real.exp 1*C₀)*d, by positivity, ?_⟩
  intro z hz s r hs hr hr1 hsep ht1
  obtain ⟨N, hN, hi, hfin, heq, hcmp⟩ := dual_source_separated_regions_comparison
    P X Xc hX hc hm hcont γ hγ hγ₂ M hM α₁ α₂ α₃ z hz s r hs hr hr1 hsep q hq
  refine ⟨N, hN, hi, hfin, heq, ?_⟩
  have hD := (reflected_separated_region_geometry s r hs hr hr1 hsep).2.2.2.2.2.2.2.2
  have ha : dualSeparatedInverseMoment P M γ α₁ α₂ α₃ q z s r ≤ ENNReal.ofReal C₀ := by
    apply le_trans (lintegral_mono ?_) (hguard z hz)
    intro ω
    simp only [ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow ((lintegral_mono_set hD).trans (le_add_left le_rfl)) hq.le)
  dsimp only at hcmp
  rw [show γ^2*(3*(s/r))/2*(q^2+q) = d*(s/r) by ring] at hcmp
  convert dual_lateral_comparison_real_bound
    (dualSeparatedInverseMoment P M γ α₁ α₂ α₃ q z s r)
    (dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ q z s r)
    _ C₀ (mul_nonneg hd.le (div_pos hs hr).le) ht1 hC₀.le ha hcmp.1 hcmp.2 using 1
  ring

/-! Actual lateral decoupling is negligible at the prescribed dual fusion exponent. -/

/-- The restarted inner radius divided by the retained exterior radius. -/
theorem dual_restart_radius_ratio (z : ℂ) (hz : z ≠ 0) (h ξ : ℝ) :
    (Real.exp (-h)*‖z‖)/‖z‖^(1-ξ) = Real.exp (-h)*‖z‖^ξ := by
  have hn := norm_pos_iff.mpr hz
  have hr := Real.rpow_pos_of_pos hn (1-ξ)
  have he : ‖z‖ = ‖z‖^(1-ξ)*‖z‖^ξ := by
    rw [← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]
  rw [mul_div_assoc]
  grind

/-! Removing the deterministic circle boundary from the literal retained region. -/

/-- The retained mass `dualOuterMass` is exactly the full open region required by comparison. -/
theorem dual_outerMass_eq_comparison_region (γ α₁ α₂ α₃ ξ : ℝ) (hγ : γ ≠ 0) (z : ℂ)
    (μ : Measure ℂ) (h0 : μ {0} = 0) (h1 : μ {1} = 0)
    (hz : ‖z‖ < ‖z‖ ^ (1 - ξ))
    (hs : μ (Metric.sphere 0 (‖z‖ ^ (1 - ξ))) = 0) :
    dualOuterMass γ α₁ α₂ α₃ μ z ξ =
      ∫⁻ x in {x : ℂ | ‖z‖ ^ (1 - ξ) < ‖x‖} ∩ ({0, 1})ᶜ,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ := by
  exact (by
      exact dual_outerMass_eq_kernel_integral γ α₁ α₂ α₃ ξ hγ z μ h0 h1 hz ▸ reflected_exterior_integral_open μ _ hs _) ▸ reflected_open_exterior_remove_roots μ _ ((norm_nonneg z).trans_lt hz) h1 _

/-- The supplied ordinary GMC has precisely the open retained mass almost surely. -/
theorem dual_source_outerMass_eq_comparison_region
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ ξ : ℝ) (z : ℂ) (hz : ‖z‖ < ‖z‖ ^ (1 - ξ)) :
    ∀ᵐ ω ∂P, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ =
      ∫⁻ x in {x : ℂ | ‖z‖ ^ (1 - ξ) < ‖x‖} ∩ ({0, 1})ᶜ,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω := by
  filter_upwards [reflected_gmc_sphere_null P X hX γ hγ hγ₂ M hM 0 0,
    reflected_gmc_sphere_null P X hX γ hγ hγ₂ M hM 1 0,
    reflected_gmc_sphere_null P X hX γ hγ hγ₂ M hM 0 (‖z‖ ^ (1 - ξ))]
      with ω h0 h1 hs
  simp only [Metric.sphere_zero] at h0 h1
  exact dual_outerMass_eq_comparison_region γ α₁ α₂ α₃ ξ hγ.ne' z _ h0 h1 hz hs

/-! # The zero kernel with an independent retained radius -/

/-- The literal dual mass at zero, retaining points outside a supplied radius. -/
def dualRetainedZeroMass (γ α₁ α₂ α₃ r : ℝ) (μ : Measure ℂ) : ℝ≥0∞ :=
  coulombMass γ (μ.restrict {x : ℂ | r ≤ ‖x‖}) ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃

/-- The retained zero mass is a measurable functional of the supplied measure. -/
theorem dual_retainedZero_measure_measurable (γ α₁ α₂ α₃ r : ℝ) :
    Measurable (dualRetainedZeroMass γ α₁ α₂ α₃ r) := by
  have hD : MeasurableSet {x : ℂ | r ≤ ‖x‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  convert Measure.measurable_lintegral ((measurable_coulombWeight γ ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃).indicator hD) using 1
  funext μ
  rw [lintegral_indicator hD]
  rfl

/-- A fixed disk is retained at every radius at most one. -/
theorem dual_retainedZero_fixed_disk_lower (γ α₁ α₂ α₃ r : ℝ) (μ : Measure ℂ)
    (hr : r ≤ 1) :
    ENNReal.ofReal (2 ^ (-∑ i : Fin 3, |γ * (![-2 / γ, α₁, α₂]) i|) *
      4 ^ (-|γ * α₃|)) * μ (Metric.ball (3 : ℂ) (1 / 8)) ≤
      dualRetainedZeroMass γ α₁ α₂ α₃ r μ := by
  let D : Set ℂ := {x | r ≤ ‖x‖}
  have hy : ∀ i : Fin 3, ‖(![0, 0, 1] : Fin 3 → ℂ) i‖ ≤ 1 := by
    intro i
    fin_cases i <;> simp
  have h := coulombMass_fixed_disk_lower γ (μ.restrict D)
    (![-2 / γ, α₁, α₂] : Fin 3 → ℝ) _ α₃ hy
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr (by
    intro x hx
    have hdist : ‖x - 3‖ < 1 / 8 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hh := norm_sub_norm_le (3 : ℂ) x
    conv at hh => lhs; lhs; norm_num
    rw [norm_sub_rev] at hh
    exact hr.trans (by linarith))] at h
  exact h

/-- Uniform inverse moments of the literal retained mass, at every nonnegative inverse order. -/
theorem dual_retainedZero_inverse_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ q : ℝ) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, r ≤ 1 →
      (∫⁻ ω, dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q) ∂P) ≤
        ENNReal.ofReal C := by
  let w := (2 : ℝ) ^ (-∑ i : Fin 3, |γ * (![-2 / γ, α₁, α₂]) i|) *
    (4 : ℝ) ^ (-|γ * α₃|)
  have hw : 0 < w := by positivity
  obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ₂ M hM
    (-q) (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) {3} isCompact_singleton
  let C := w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ * (-q) - γ ^ 2 * (-q) ^ 2 / 2))
  refine ⟨C, (by positivity), ?_⟩
  intro r hr
  have hb (ω : Ω) : dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q) ≤
      ENNReal.ofReal (w ^ (-q)) * M ω (Metric.ball 3 (1 / 8)) ^ (-q) := by
    have hanti : dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q) ≤
        (ENNReal.ofReal w * M ω (Metric.ball 3 (1 / 8))) ^ (-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (dual_retainedZero_fixed_disk_lower γ α₁ α₂ α₃ r _ hr) hq)
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
      let _ := hM.1 ω
      exact measure_ne_top _ _),
      ENNReal.ofReal_rpow_of_pos hw] at hanti
  refine le_trans (lintegral_mono hb) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_le_of_eq ?_ (ENNReal.ofReal_mul (Real.rpow_pos_of_pos hw _).le).symm
  exact mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2

/-! # Positivity, finiteness, and the literal deleted-disk splitting -/

/-- The retained zero mass equals its real-kernel integral when the fixed roots have no atoms. -/
theorem dual_retainedZero_kernel_integral (γ α₁ α₂ α₃ r : ℝ) (hγ : γ ≠ 0) (μ : Measure ℂ)
    (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    dualRetainedZeroMass γ α₁ α₂ α₃ r μ =
      ∫⁻ x in {x : ℂ | r ≤ ‖x‖}, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂μ := by
  have h0r : (μ.restrict ({x | r ≤ ‖x‖})) {0} = 0 := by
    apply le_zero_iff.mp
    simpa using (measure_mono inter_subset_left).trans_eq h0
  exact (dual_kernel_integral_eq_coulombMass γ α₁ α₂ α₃ hγ 0 _ h0r h0r (by
    apply le_zero_iff.mp
    simpa using (measure_mono inter_subset_left).trans_eq h1)).symm

/-- The retained zero mass is bounded by the full zero mass without any atom hypothesis. -/
theorem dual_retainedZero_le_full (γ α₁ α₂ α₃ r : ℝ) (μ : Measure ℂ) :
    dualRetainedZeroMass γ α₁ α₂ α₃ r μ ≤
      coulombMass γ μ ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃ :=
  lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

/-- The full zero mass splits into the retained mass and exactly the deleted open disk. -/
theorem dual_retainedZero_split (γ α₁ α₂ α₃ r : ℝ) (hγ : γ ≠ 0) (μ : Measure ℂ)
    (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    coulombMass γ μ ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃ =
      dualRetainedZeroMass γ α₁ α₂ α₃ r μ +
        ∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂μ := by
  rw [← dual_kernel_integral_eq_coulombMass γ α₁ α₂ α₃ hγ 0 μ h0 h0 h1,
    dual_retainedZero_kernel_integral γ α₁ α₂ α₃ r hγ μ h0 h1]
  exact (lintegral_add_compl _ (isClosed_le continuous_const continuous_norm).measurableSet).symm.trans (by rw [show {x : ℂ | r ≤ ‖x‖}ᶜ = Metric.ball 0 r by
                                                                                                              ext x
                                                                                                              simp only [mem_compl_iff, mem_ofPred_eq, not_le, Metric.mem_ball, dist_zero_right]])

/-- The retained zero mass of a supplied GMC is almost surely strictly positive and finite. -/
theorem dual_retainedZero_ae_positive_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ r : ℝ) (hr : r ≤ 1)
    (hα₁ : α₁ - 2 / γ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    ∀ᵐ ω ∂P, 0 < dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ∧
      coulombMass γ (M ω) ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃ < ⊤ := by
  filter_upwards [gmc_ball_mass_pos_ae P X hX γ hγ hγ₂ M hM 3 (1 / 8) (by norm_num),
    gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
    gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1,
    reflected_rho_ae_finite P X hX γ hγ hγ₂ M hM (α₁ - 2 / γ) α₂ α₃ hα₁ hα₂ hα₃]
      with ω hb h0 h1 hf
  refine ⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hb.ne').trans_le (dual_retainedZero_fixed_disk_lower γ α₁ α₂ α₃ r _ hr), ?_⟩
  rw [← dual_kernel_integral_eq_coulombMass γ α₁ α₂ α₃ hγ.ne' 0 _ h0 h0 h1,
    dual_zero_kernel_integral_eq_rho γ α₁ α₂ α₃ hγ.ne' (M ω) h0 h1]
  exact hf

/-! # Uniform rooted lower bounds for the actual dual retained mass

The source's rooted inverse moment is bounded using a fixed retained disk.
The rooting point can be anywhere; no subcritical charge condition at it is used.
-/

/-- One fixed disk controls every rooted dual retained mass simultaneously. -/
theorem dual_rooted_retainedZero_fixed_disk_lower (γ α₁ α₂ α₃ r : ℝ) (μ : Measure ℂ)
    (u : ℂ) (hr : r ≤ 1) :
    ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2) *
      (2 ^ (-∑ i : Fin 3, |γ * (![-2 / γ, α₁, α₂]) i|) *
        4 ^ (-|γ * α₃|))) * μ (Metric.ball 3 (1 / 8)) ≤
      dualRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u μ) := by
  /- The covariance lower bound survives the actual moving spatial restriction. -/
  have dual_rooted_retainedZero_lower :
      ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) *
          dualRetainedZeroMass γ α₁ α₂ α₃ r μ ≤
        dualRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u μ) := by
    let D : Set ℂ := {x | r ≤ ‖x‖}
    have he : (gmcRootedMeasure γ u μ).restrict D = gmcRootedMeasure γ u (μ.restrict D) := restrict_withDensity (isClosed_le continuous_const continuous_norm).measurableSet _
    unfold dualRetainedZeroMass
    exact he ▸ fusion_rootedCoulombMass_lower γ u _ _ _ α₃
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  exact (mul_le_mul' le_rfl (dual_retainedZero_fixed_disk_lower γ α₁ α₂ α₃ r μ hr)).trans (dual_rooted_retainedZero_lower)

/-! # Uniform inverse moments of the rooted dual exterior mass

A fixed insertion-free disk controls the source's rooted inverse moment for
all rooting points, including exterior points and the totalized diagonal.
-/

/-! # The deleted-disk bound weighted by the retained zero mass -/

/-- The zero retained inverse weight has the deleted-disk power, uniformly at all
small radii, by the literal rooted identity and actual spatial integral. -/
theorem dual_retainedZero_deleted_weight_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ q : ℝ) (hq : 0 ≤ q) (hβ : γ * α₁ < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      (∫⁻ ω, (∫⁻ x in Metric.ball 0 r,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂M ω) *
          dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q) ∂P) ≤
            ENNReal.ofReal (C * r ^ (4 - γ * α₁)) := by
  /- Uniform inverse moments of the literal retained mass, at every nonnegative inverse order. -/
  have dual_rooted_retainedZero_inverse_moment_uniform :
      ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂ) (r : ℝ), r ≤ 1 →
        (∫⁻ ω, dualRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u (M ω)) ^ (-q) ∂P) ≤
          ENNReal.ofReal C := by
    let w := Real.exp (-γ ^ 2 * Real.log 2) * (2 ^ (-∑ i : Fin 3, |γ * (![-2 / γ, α₁, α₂]) i|) *
      4 ^ (-|γ * α₃|))
    have hw : 0 < w := by positivity
    obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ₂ M hM
      (-q) (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) {3} isCompact_singleton
    let C := w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ * (-q) - γ ^ 2 * (-q) ^ 2 / 2))
    refine ⟨C, (by positivity), ?_⟩
    intro u r hr
    have hb (ω : Ω) : dualRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u (M ω)) ^ (-q) ≤
        ENNReal.ofReal (w ^ (-q)) * M ω (Metric.ball 3 (1 / 8)) ^ (-q) := by
      have hanti : dualRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u (M ω)) ^ (-q) ≤
          (ENNReal.ofReal w * M ω (Metric.ball 3 (1 / 8))) ^ (-q) := by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (dual_rooted_retainedZero_fixed_disk_lower γ α₁ α₂ α₃ r _ u hr) hq)
      rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
        let _ := hM.1 ω
        exact measure_ne_top _ _),
        ENNReal.ofReal_rpow_of_pos hw] at hanti
    refine le_trans (lintegral_mono hb) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_of_le_of_eq ?_ (ENNReal.ofReal_mul (Real.rpow_pos_of_pos hw _).le).symm
    exact mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2
  obtain ⟨C₁, hC₁, hb⟩ := dual_rooted_retainedZero_inverse_moment_uniform
  obtain ⟨C₂, hC₂, hs⟩ := dual_deleted_disk_spatial_bound γ α₁ α₂ α₃ hβ
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  intro r hr hr₁
  let f : ℂ → ℝ≥0∞ := (Metric.ball 0 r).indicator
    (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x))
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp
    (dual_kernel_measurable γ α₁ α₂ α₃ 0)).indicator measurableSet_ball
  have he (ν : Measure ℂ) : (∫⁻ x, f x ∂ν) =
      ∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂ν :=
    lintegral_indicator measurableSet_ball _
  /- Rooting the deleted spatial weight keeps the same literal retained mass. -/
  have hroot :
      (∫⁻ ω, ∫⁻ u, f u * dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-q)
          ∂M ω ∂P) =
        ∫⁻ u, ∫⁻ ω, f u *
          dualRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u (M ω)) ^ (-q)
            ∂P ∂gmcReferenceMeasure := by
    apply DOZZ.equatorGFF_rooted_GMC_identity P X hX γ hγ hγ₂ M hM
      (fun u _ μ => f u * dualRetainedZeroMass γ α₁ α₂ α₃ r μ ^ (-q))
    exact (hf.comp measurable_fst).mul
      (((dual_retainedZero_measure_measurable γ α₁ α₂ α₃ r).comp
        (measurable_snd.comp measurable_snd)).pow_const _)
  simp_rw [lintegral_mul_const _ hf, he] at hroot
  rw [hroot]
  refine le_of_le_of_eq (b := ENNReal.ofReal (C₂ * r ^ (4 - γ * α₁)) * ENNReal.ofReal C₁) ?_ ?_
  · trans ∫⁻ u, f u * ENNReal.ofReal C₁ ∂gmcReferenceMeasure
    · apply lintegral_mono
      intro u
      dsimp only
      rw [lintegral_const_mul' _ _ (by by_cases hu : u ∈ Metric.ball 0 r <;> simp [f, hu])]
      bound
    exact le_of_eq_of_le (lintegral_mul_const _ hf) (mul_le_mul' (by rw [he]; exact hs r hr hr₁) le_rfl)
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-! # Rooting the actual dual retained inverse mass

This is the nonnegative Girsanov identity used in the dual outer correction.
Both spatial restrictions and the supplied chaos measure are retained literally.
-/

/-- The actual retained dual mass is a measurable functional of its supplied measure. -/
theorem dual_outerMass_measure_measurable (γ α₁ α₂ α₃ ξ : ℝ) (z : ℂ) :
    Measurable (fun μ : Measure ℂ => dualOuterMass γ α₁ α₂ α₃ μ z ξ) := by
  let D : Set ℂ := {x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}
  have hD : MeasurableSet D := (isClosed_le continuous_const continuous_norm).measurableSet
  have hm := Measure.measurable_lintegral ((measurable_coulombWeight γ ![-2 / γ, α₁, α₂] ![z, 0, 1] α₃).indicator hD)
  measurability

/-- The rooted formula for every nonnegative deterministic spatial weight and inverse order. -/
theorem dual_outerMass_rooted_weight_identity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ ξ q : ℝ) (z : ℂ) (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, ∫⁻ u, f u * dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂M ω ∂P) =
      ∫⁻ u, ∫⁻ ω, f u *
        dualOuterMass γ α₁ α₂ α₃ (gmcRootedMeasure γ u (M ω)) z ξ ^ (-q)
          ∂P ∂gmcReferenceMeasure := by
  apply DOZZ.equatorGFF_rooted_GMC_identity P X hX γ hγ hγ₂ M hM
    (fun u _ μ => f u * dualOuterMass γ α₁ α₂ α₃ μ z ξ ^ (-q))
  exact (hf.comp measurable_fst).mul
    (((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp
      (measurable_snd.comp measurable_snd)).pow_const _)

/-! # The actual rooted deleted-disk expectation -/

/-- Rooting and spatial integration give the deleted-disk power for the actual
retained inverse mass, uniformly in the insertion and retained radius. -/
theorem dual_deleted_disk_rooted_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ q : ℝ) (hq : 0 ≤ q) (hβ : γ * α₁ < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (ξ r : ℝ), ‖z‖ ≤ 1 → ‖z‖ ^ (1 - ξ) ≤ 1 →
      0 < r → r ≤ 1 / 2 →
      (∫⁻ ω, (∫⁻ x in Metric.ball 0 r,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂M ω) *
          dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P) ≤
            ENNReal.ofReal (C * r ^ (4 - γ * α₁)) := by
  /- The actual weighted inverse moment is bounded by a deterministic spatial integral. -/
  have dual_outerMass_rooted_weight_bound :
      ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (ξ : ℝ), ‖z‖ ≤ 1 → ‖z‖ ^ (1 - ξ) ≤ 1 →
        ∀ f : ℂ → ℝ, Measurable f →
          (∫⁻ ω, ∫⁻ u, ENNReal.ofReal (f u) *
            dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂M ω ∂P) ≤
            ENNReal.ofReal C * (∫⁻ u, ENNReal.ofReal (f u) ∂gmcReferenceMeasure) := by
    obtain ⟨C, hC, hb⟩ := dual_rooted_outerMass_inverse_moment_uniform
      P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ q hq
    refine ⟨C, hC, ?_⟩
    intro z ξ hz hr f hf
    rw [dual_outerMass_rooted_weight_identity P X hX γ hγ hγ₂ M hM
      α₁ α₂ α₃ ξ q z (fun u => ENNReal.ofReal (f u)) (ENNReal.measurable_ofReal.comp hf)]
    calc
      _ ≤ ∫⁻ u, ENNReal.ofReal (f u) * ENNReal.ofReal C ∂gmcReferenceMeasure := by
        apply lintegral_mono
        intro u
        simp [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        bound
      _ = _ := by
        have he := lintegral_mul_const (μ := gmcReferenceMeasure) (ENNReal.ofReal C) (ENNReal.measurable_ofReal.comp hf)
        grind
  obtain ⟨C₁, hC₁, hb⟩ := dual_outerMass_rooted_weight_bound
  obtain ⟨C₂, hC₂, hs⟩ := dual_deleted_disk_spatial_bound γ α₁ α₂ α₃ hβ
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  intro z ξ r hz hcut hr hr₁
  let D := Metric.ball (0 : ℂ) r
  let f := D.indicator (dualFusionKernel γ α₁ α₂ α₃ 0)
  have he : (fun x => ENNReal.ofReal (f x)) =
      D.indicator (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x)) := by
    funext x
    by_cases hx : x ∈ D <;> simp [f, hx]
  have ht := hb z ξ hz hcut f ((dual_kernel_measurable γ α₁ α₂ α₃ 0).indicator measurableSet_ball)
  simp_rw [show ∀ x, ENNReal.ofReal (f x) = D.indicator
    (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x)) x from fun x => congrFun he x] at ht
  rw [lintegral_indicator measurableSet_ball] at ht
  have heω (ω : Ω) : (∫⁻ u, D.indicator
      (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x)) u *
        dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂M ω) =
      (∫⁻ x in D, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂M ω) *
        dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) := by
    have hfi : Measurable (D.indicator
        (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x))) :=
      (ENNReal.measurable_ofReal.comp (dual_kernel_measurable γ α₁ α₂ α₃ 0)).indicator measurableSet_ball
    rw [lintegral_mul_const _ hfi, lintegral_indicator measurableSet_ball]
  simp_rw [heω] at ht
  exact ht.trans ((mul_le_mul' le_rfl (hs r hr hr₁)).trans_eq (by
    rw [← ENNReal.ofReal_mul hC₁.le]
    congr 1
    ring))

/-! The actual intermediate annulus is dominated by the rooted deleted zero-kernel disk. -/

/-- Away from a disk proportional to the moving root, the dual density is at most a fixed
multiple of the zero density, with no condition on the other charges. -/
theorem dual_kernel_relative_upper (γ α₁ α₂ α₃ R : ℝ) (_hR : 0 ≤ R) (z x : ℂ)
    (hsep : ‖z‖ ≤ R*‖x‖) :
    dualFusionKernel γ α₁ α₂ α₃ z x ≤
      (1+R)^2*dualFusionKernel γ α₁ α₂ α₃ 0 x := by
  have hn : ‖x-z‖ ≤ (1+R)*‖x‖ := by
    refine le_trans (norm_sub_le _ _) ?_
    refine le_of_le_of_eq (add_le_add le_rfl hsep) ?_
    ring
  have hs :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  let W := normPlus x^(γ*(α₁+α₂+α₃-2/γ)) /
    (‖x‖^(γ*α₁)*‖x-1‖^(γ*α₂))
  have hp : 0 ≤ normPlus x := (zero_lt_one.trans_le (le_max_left _ _)).le
  have hW : 0 ≤ W := by positivity
  have hm := mul_le_mul_of_nonneg_right hs hW
  unfold dualFusionKernel
  simp only [sub_zero, Real.rpow_two]
  grind

/-- The literal intermediate annular mass is bounded by a multiple of the deleted zero disk
for any measure, before averaging. -/
theorem dual_discarded_annulus_mass_bound (γ α₁ α₂ α₃ h r : ℝ)
    (z : ℂ) (μ : Measure ℂ) :
    (∫⁻ x in {x : ℂ | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < r},
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ) ≤
      ENNReal.ofReal ((1+Real.exp h)^2)*
        ∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂μ := by
  trans ∫⁻ x in ({x : ℂ | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < r}), ENNReal.ofReal ((1+Real.exp h)^2)*
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂μ
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem ((isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet)] with x hx
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (dual_kernel_relative_upper γ α₁ α₂ α₃
      _ (Real.exp_pos _).le z x (by
        have hb := mul_le_mul_of_nonneg_left hx.1 (Real.exp_pos h).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hb
        exact hb))
  exact le_of_eq_of_le (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top) (mul_le_mul' le_rfl (lintegral_mono_set (by
    intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using hx.2)))

/-- Rooted inverse weighting makes the intermediate annulus negligible at the dual scale. -/
theorem dual_discarded_annulus_rooted_littleO
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ q ξ κ h : ℝ) (hq : 0 ≤ q) (hβ : γ*α₁ < 4) (hξ1 : ξ < 1)
    (hslack : κ < (1-ξ)*(4-γ*α₁)) :
    Tendsto (fun z =>
      (∫⁻ ω, (∫⁻ x in {x : ℂ | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)},
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)*
          dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P).toReal / ‖z‖^κ)
      (𝓝[≠] 0) (𝓝 0) := by
  /- The actual rooted deleted-disk term is negligible at the dual fusion power. -/
  have dual_deleted_disk_rooted_littleO :
      Tendsto (fun z =>
        (∫⁻ ω, (∫⁻ x in Metric.ball 0 (‖z‖ ^ (1 - ξ)),
          ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂M ω) *
            dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P).toReal / ‖z‖ ^ κ)
        (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
    let F : ℂ → ℝ := fun z =>
      (∫⁻ ω, (∫⁻ x in Metric.ball 0 (‖z‖ ^ (1 - ξ)),
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂M ω) *
          dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P).toReal
    obtain ⟨C, hC, hb⟩ := dual_deleted_disk_rooted_bound P X hX γ hγ hγ₂ M hM
      α₁ α₂ α₃ q hq hβ
    have hn : Tendsto (‖·‖)
        (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    have hc : Tendsto (‖·‖ ^ (1 - ξ))
        (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
      have he := sub_pos.mpr hξ1
      simpa only [Function.comp_def, Real.zero_rpow he.ne'] using
        ((Real.continuous_rpow_const he.le).tendsto 0).comp hn
    exact (isComplexLittleOAtZero_ofReal_iff κ F).mp
      (isComplexLittleOAtZero_of_norm_le_power hslack (by
        filter_upwards [hn.eventually (gt_mem_nhds zero_lt_one),
          hc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
          self_mem_nhdsWithin] with z hz hzcut hz0
        have hbz := hb z ξ _ hz.le (by linarith)
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _) hzcut.le
        rw [← Real.rpow_mul (norm_nonneg z)] at hbz
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbz).trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg z) _)))))
  let C := (1+Real.exp h)^2
  let F := fun z => ∫⁻ ω, (∫⁻ x in Metric.ball 0 (‖z‖^(1-ξ)),
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂M ω)*
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P
  have hmajor := (dual_deleted_disk_rooted_littleO).const_mul C
  simp only [mul_zero] at hmajor
  apply squeeze_zero' (Eventually.of_forall fun z =>
    div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg z) κ)) ?_ hmajor
  obtain ⟨C₀, _, hb⟩ := dual_deleted_disk_rooted_bound P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ q hq hβ
  have hn : Tendsto (‖·‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hr := ((Real.continuous_rpow_const (sub_nonneg.mpr hξ1.le)).tendsto 0).comp hn
  simp only [Function.comp_def, Real.zero_rpow (sub_pos.mpr hξ1).ne'] at hr
  filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds zero_lt_one),
    hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with z hz0 hz hcut
  have he : (∫⁻ ω, (∫⁻ x in {x : ℂ | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)},
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)*
        dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ∂P) ≤ ENNReal.ofReal C*F z := by
    refine le_of_le_of_eq (lintegral_mono fun ω => mul_le_mul' (dual_discarded_annulus_mass_bound
      γ α₁ α₂ α₃ h _ z _) le_rfl) ?_
    simp_rw [mul_assoc]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hre := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hb z ξ _ hz.le (by linarith)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _) hcut.le))) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hre
  simpa [mul_div_assoc] using div_le_div_of_nonneg_right hre (Real.rpow_nonneg (norm_nonneg z) κ)

/-! Positive finite retained source masses for the signed Pareto expectations. -/

/-- The actual retained source mass is positive and finite on one full-measure event. -/
theorem dual_source_outerMass_positive_finite_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ ξ : ℝ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1)
    (hr : ‖z‖^(1-ξ) ≤ 1) :
    ∀ᵐ ω ∂P, 0 < dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ∧
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ < ⊤ := by
  have hfull := reflected_coulombMass_ae_finite P X hX γ hγ hγ₂ M hM
    ![z,0,1] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all) ![-2/γ,α₁,α₂] α₃ (by
      intro i
      fin_cases i
      · change -2/γ < _
        rw [neg_div]
        unfold Q
        have hinv : 0 < 2/γ := div_pos (by norm_num) hγ
        have hhalf : 0 < γ/2 := half_pos hγ
        linarith
      · exact hα₁
      · exact hα₂) hα₃
  have hmeas : AEMeasurable (fun ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ) P :=
    (dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)
  obtain ⟨C, _, hb⟩ := dual_outerMass_inverse_moment_uniform P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ 1 (by norm_num)
  have hInv : (∫⁻ ω, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-(1 : ℝ)) ∂P) < ⊤ :=
    (hb z ξ hz hr).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [hfull, ae_lt_top' (hmeas.pow_const _) hInv.ne] with ω hf hi
  constructor
  · apply pos_iff_ne_zero.mpr
    intro he
    rw [he, ENNReal.zero_rpow_of_neg (by norm_num : -(1 : ℝ) < 0)] at hi
    exact lt_irrefl _ hi
  · exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hf

/-! Finiteness of the literal full dual kernel on the supplied ordinary chaos. -/

/-! The exact actual mass decomposition into inner, intermediate and exterior regions. -/

/-- The actual full kernel mass splits into the two separated comparison masses plus the
literal intervening annulus. Only the null outer circle and null insertion roots are removed. -/
theorem dual_kernel_separated_split (γ α₁ α₂ α₃ s r : ℝ) (_hs : 0 < s) (hsr : s ≤ r)
    (z : ℂ) (μ : Measure ℂ) (h0 : μ {0} = 0) (h1 : μ {1} = 0)
    (hc : μ (Metric.sphere 0 r) = 0) :
    (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ) =
      ((∫⁻ x in reflected_innerRegion s, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ)+
       (∫⁻ x in reflected_outerRegion r, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ))+
       ∫⁻ x in {x : ℂ | s ≤ ‖x‖ ∧ ‖x‖ < r},
         ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ := by
  let k := fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)
  let D := {x : ℂ | s ≤ ‖x‖ ∧ ‖x‖ < r}
  have hI : MeasurableSet (reflected_innerRegion s) :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hO : MeasurableSet (reflected_outerRegion r) :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_singleton.union isClosed_singleton).measurableSet.compl
  have hD : MeasurableSet D :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have he : k =ᵐ[μ] fun x =>
      ((reflected_innerRegion s).indicator k x+(reflected_outerRegion r).indicator k x)+D.indicator k x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0,
      measure_eq_zero_iff_ae_notMem.mp h1, measure_eq_zero_iff_ae_notMem.mp hc] with x hx0 hx1 hxc
    have hx0' : x ≠ 0 := by assumption
    have hx1' : x ≠ 1 := by assumption
    have hxr : ‖x‖ ≠ r := by simpa using hxc
    by_cases hxs : ‖x‖ < s
    · have hxxr := hxs.trans_le hsr
      have hix : x ∈ reflected_innerRegion s := ⟨norm_pos_iff.mpr hx0',hxs⟩
      have hox : x ∉ reflected_outerRegion r := ((not_lt_of_ge hxxr.le) ·.1)
      have hdx : x ∉ D := ((not_le_of_gt hxs) ·.1)
      simp [indicator_of_mem hix, indicator_of_notMem hox, indicator_of_notMem hdx, add_zero]
    · have hix : x ∉ reflected_innerRegion s := (hxs ·.2)
      by_cases hxxr : ‖x‖ < r
      · have hdx : x ∈ D := ⟨le_of_not_gt hxs,hxxr⟩
        have hox : x ∉ reflected_outerRegion r := ((not_lt_of_ge hxxr.le) ·.1)
        simp only [indicator_of_notMem hix, indicator_of_notMem hox, indicator_of_mem hdx,
          zero_add, add_zero]
      · have hrx : r < ‖x‖ := lt_of_le_of_ne (le_of_not_gt hxxr) hxr.symm
        have hox : x ∈ reflected_outerRegion r := ⟨hrx, by simp [hx0',hx1']⟩
        have hdx : x ∉ D := (hxxr ·.2)
        simp only [indicator_of_notMem hix, indicator_of_mem hox, indicator_of_notMem hdx,
          zero_add, add_zero]
  rw [lintegral_congr_ae he, lintegral_add_left]
  · rw [lintegral_add_left, lintegral_indicator hI, lintegral_indicator hO, lintegral_indicator hD]
    exact (dual_kernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal.indicator hI
  · exact ((dual_kernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal.indicator hI).add
      ((dual_kernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal.indicator hO)

end DOZZ.Proofs
