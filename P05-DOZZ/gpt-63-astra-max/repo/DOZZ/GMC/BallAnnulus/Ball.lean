/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Sharp two-sided bounds on small balls with arbitrary compact centers. -/

/-! Extending a sharp small-radius estimate over a bounded radius interval. -/

/-- Uniform positive lower and finite upper bounds on coarse radii extend a sharp
small-radius bound to the full interval up to one. -/
theorem gmc_twoSided_radius_extend
    {S : Type*} (f : S → ℝ → ℝ≥0∞) (ξ a : ℝ) (ha : 0 < a)
    (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hsmall : ∀ z r, 0 < r → r ≤ a →
      ENNReal.ofReal (C₀⁻¹ * r ^ ξ) ≤ f z r ∧ f z r ≤ ENNReal.ofReal (C₀ * r ^ ξ))
    (l u : ℝ) (hl : 0 < l) (hu : 0 ≤ u)
    (hlarge : ∀ z r, a ≤ r → r ≤ 1 → ENNReal.ofReal l ≤ f z r ∧ f z r ≤ ENNReal.ofReal u) :
    ∃ C : ℝ, 0 < C ∧ ∀ z r, 0 < r → r ≤ 1 →
      ENNReal.ofReal (C⁻¹ * r ^ ξ) ≤ f z r ∧ f z r ≤ ENNReal.ofReal (C * r ^ ξ) := by
  let d := a ^ |ξ|
  let D := a ^ (-|ξ|)
  have hd : 0 < d := Real.rpow_pos_of_pos ha _
  have hD : 0 < D := Real.rpow_pos_of_pos ha _
  let C := C₀ + u/d + D/l + 1
  have hC : 0 < C := by positivity
  have hCC₀ : C₀ ≤ C := by linarith [div_nonneg hu hd.le, (div_pos hD hl).le]
  have huC : u/d ≤ C := by linarith [div_nonneg hu hd.le, (div_pos hD hl).le]
  have hDC : D/l ≤ C := by linarith [div_nonneg hu hd.le]
  refine ⟨C, hC, ?_⟩
  intro z r hr hr1
  by_cases hra : r ≤ a
  · obtain ⟨hlo, hup⟩ := hsmall z r hr hra
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ hC hC₀).mpr hCC₀) (Real.rpow_nonneg hr.le _))).trans hlo,
      hup.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCC₀
        (Real.rpow_nonneg hr.le _)))⟩
  · have har := le_of_not_ge hra
    have hrD :=
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 (neg_abs_le ξ)).trans
        (Real.rpow_le_rpow_of_nonpos ha har (neg_nonpos.mpr (abs_nonneg ξ)))
    obtain ⟨hlo, hup⟩ := hlarge z r har hr1
    constructor
    · apply le_trans (ENNReal.ofReal_le_ofReal ?_) hlo
      have hDl := (div_le_iff₀ hl).mp hDC
      have hh : r ^ ξ / C ≤ l := (div_le_iff₀ hC).mpr (by linarith)
      grind
    · apply hup.trans (ENNReal.ofReal_le_ofReal ?_)
      exact ((div_le_iff₀ hd).mp huC).trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow ha.le har (abs_nonneg ξ)).trans
        (Real.rpow_le_rpow_of_exponent_ge hr hr1 (le_abs_self ξ))) hC.le)

/-! The two-sided ball estimate `DOZZ.equatorGFF_GMC_ball_moment_bound`, including every negative
moment order. -/

/-- Two-sided ball-mass scaling with one constant uniform on compact center sets. See
[KRV, (momentscaling)]. -/
theorem equatorGFF_GMC_ball_moment_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (p : ℝ) (hp : p < 4 / γ ^ 2) (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ENNReal.ofReal (C⁻¹ * Real.rpow ε (γ * Q γ * p - γ ^ 2 * p ^ 2 / 2)) ≤
          gmcMassMoment P M (Metric.ball z ε) p ∧
        gmcMassMoment P M (Metric.ball z ε) p ≤
          ENNReal.ofReal (C * Real.rpow ε (γ * Q γ * p - γ ^ 2 * p ^ 2 / 2)) := by
  /- Reference scaling and uniform location transport give both sides at every real
subcritical order, including all inverse orders. -/
  have gmc_compact_small_ball_twoSided_bound :
      ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1/8 →
        ENNReal.ofReal (C⁻¹ * r ^ gmcScaleExponent γ p) ≤
          gmcMassMoment P M (Metric.ball z r) p ∧
        gmcMassMoment P M (Metric.ball z r) p ≤
          ENNReal.ofReal (C * r ^ gmcScaleExponent γ p) := by
    obtain ⟨B, hB, hnorm⟩ := hK.isBounded.exists_pos_norm_le
    let R := B+1
    have hR : 0 ≤ R := by positivity
    let T : ℝ≥0∞ := ENNReal.ofReal (Real.exp
      (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1+R))) / 2 * |p ^ 2-p|)) *
        ENNReal.ofReal ((1+R)^4) ^ |p|
    have hTtop : T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (abs_nonneg p) ENNReal.ofReal_ne_top)
    have hTpos : 0 < T := by
      apply ENNReal.mul_pos
      · positivity
      · positivity
    let t := T.toReal
    have ht : 0 < t := ENNReal.toReal_pos hTpos.ne' hTtop
    have hT : T = ENNReal.ofReal t := (ENNReal.ofReal_toReal hTtop).symm
    obtain ⟨C, hC, hlocal⟩ := (gmc_local_twoSided_ball_scaling_iff
      P X hX γ hγ hγ2 M hM _ p (by norm_num) (by norm_num)).mp
        ⟨gmc_reference_ball_moment_pos P X hX γ hγ hγ2 M hM (by norm_num) le_rfl p,
         gmc_ball_moment_lt_top_any_center P X hX γ hγ hγ2 M hM 0 (1/8)
           (by norm_num) le_rfl p hp⟩
    refine ⟨t*C, mul_pos ht hC, ?_⟩
    intro z hz r hr hr8
    have hzR : ‖z‖+r ≤ R := by linarith [hnorm z hz]
    have hzeroR : ‖(0 : ℂ)‖+r ≤ R := by simp only [norm_zero, zero_add]; linarith
    have hz0 := gmc_ball_moment_transfer P X hX γ hγ hγ2 M hM z 0 r R hr hr8 hR hzR hzeroR p hp
    have h0z := gmc_ball_moment_transfer P X hX γ hγ hγ2 M hM 0 z r R hr hr8 hR hzeroR hzR p hp
    change _ ≤ T * _ at hz0 h0z
    rw [hT] at hz0 h0z
    have href := hlocal 0 r hr hr8 (by simp only [norm_zero, zero_add]; linarith)
    constructor
    · refine le_of_eq_of_le (b := ENNReal.ofReal t⁻¹ * ENNReal.ofReal (C⁻¹ * r ^ gmcScaleExponent γ p)) ?_ ?_
      · rw [← ENNReal.ofReal_mul (inv_pos.mpr ht).le]
        ring
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (href.1.trans h0z) (by positivity)) ?_
      rw [← mul_assoc]
      conv_lhs => lhs; rw [← ENNReal.ofReal_mul (inv_pos.mpr ht).le, inv_mul_cancel₀ ht.ne']; norm_num
      rw [one_mul]
    · refine le_of_le_of_eq (hz0.trans (mul_le_mul_of_nonneg_left href.2 (by positivity))) ?_
      rw [← ENNReal.ofReal_mul ht.le]; congr 1; ring
  let _ := hX.1
  obtain ⟨C₀, hC₀, hsmall⟩ := gmc_compact_small_ball_twoSided_bound
  obtain ⟨B, hB, hnorm⟩ := hK.isBounded.exists_pos_norm_le
  let O := Metric.closedBall (0 : ℂ) (B+1)
  have hO : MeasurableSet O := Metric.isClosed_closedBall.measurableSet
  have hsubset (z : K) (r : ℝ) (hr1 : r ≤ 1) : Metric.ball z.val r ⊆ O := by
    exact (ball_subset_closedBall_norm_add z.val r).trans
      (Metric.closedBall_subset_closedBall (by linarith [hnorm z.val z.property]))
  have hinner : Metric.ball 0 (1/8) ⊆ O := by
    exact (Metric.ball_subset_closedBall).trans
      (Metric.closedBall_subset_closedBall (by linarith))
  have hmono {A D : Set ℂ} (hAD : A ⊆ D) (hp0 : 0 ≤ p) :
      gmcMassMoment P M A p ≤ gmcMassMoment P M D p :=
    lintegral_mono (fun ω => ENNReal.rpow_le_rpow (measure_mono hAD) hp0)
  have hanti {A D : Set ℂ} (hAD : A ⊆ D) (hp0 : p ≤ 0) :
      gmcMassMoment P M D p ≤ gmcMassMoment P M A p :=
    by
    apply lintegral_mono
    intro ω
    change M ω D ^ p ≤ _ ^ p
    simpa only [← ENNReal.rpow_neg, neg_neg] using ENNReal.inv_le_inv.mpr
      (ENNReal.rpow_le_rpow (show M ω A ≤ M ω D from measure_mono hAD) (neg_nonneg.mpr hp0))
  have hcoarse : ∃ l u : ℝ, 0 < l ∧ 0 ≤ u ∧ ∀ z : K, ∀ r : ℝ,
      1/8 ≤ r → r ≤ 1 → ENNReal.ofReal l ≤ gmcMassMoment P M (Metric.ball z.val r) p ∧
        gmcMassMoment P M (Metric.ball z.val r) p ≤ ENNReal.ofReal u := by
    by_cases hp0 : 0 ≤ p
    · have hOt := gmc_bounded_moment_lt_top P X hX γ hγ hγ2 M hM O
        Metric.isBounded_closedBall p hp0 hp
      refine ⟨C₀⁻¹ * (1/8 : ℝ) ^ gmcScaleExponent γ p,
        (gmcMassMoment P M O p).toReal, mul_pos (inv_pos.mpr hC₀)
          (Real.rpow_pos_of_pos (by norm_num) _), ENNReal.toReal_nonneg, ?_⟩
      intro z r hr hr1
      exact ⟨(hsmall z.val z.property (1/8) (by norm_num) le_rfl).1.trans
        (hmono (Metric.ball_subset_ball hr) hp0),
        (hmono (hsubset z r hr1) hp0).trans_eq (ENNReal.ofReal_toReal hOt.ne).symm⟩
    · have hp0' : p ≤ 0 := (lt_of_not_ge hp0).le
      have hOt :=
        (hanti hinner hp0').trans_lt (gmc_ball_moment_lt_top_any_center
          P X hX γ hγ hγ2 M hM 0 (1/8) (by norm_num) le_rfl p hp)
      /- A finite random measure has strictly positive nonpositive moments, even if some masses
vanish (at negative orders their extended powers are infinite). -/
      have hOp : 0 < gmcMassMoment P M O p := by
        apply pos_iff_ne_zero.mpr
        intro hz
        have hfalse : ∀ᵐ ω ∂P, False := by
          filter_upwards [((lintegral_eq_zero_iff' ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM O hO).pow_const p)).mp hz)] with ω hω
          let _ := hM.1 ω
          exact gmc_finite_mass_nonpositive_power_ne_zero (M ω) O hp0' hω
        obtain ⟨ω, hω⟩ := hfalse.exists
        exact hω
      refine ⟨(gmcMassMoment P M O p).toReal,
        C₀ * (1/8) ^ gmcScaleExponent γ p,
        ENNReal.toReal_pos hOp.ne' hOt.ne, (by positivity), ?_⟩
      intro z r hr hr1
      exact ⟨(ENNReal.ofReal_toReal hOt.ne).le.trans (hanti (hsubset z r hr1) hp0'),
        (hanti (Metric.ball_subset_ball hr) hp0').trans
          (hsmall z.val z.property _ (by norm_num) le_rfl).2⟩
  obtain ⟨l, u, hl, hu, hcoarse⟩ := hcoarse
  obtain ⟨C, hC, hbound⟩ := gmc_twoSided_radius_extend
    _
    _ _ (by norm_num) C₀ hC₀
    (fun z => hsmall z.val z.property) l u hl hu hcoarse
  exact ⟨C, hC, fun z hz => hbound ⟨z, hz⟩⟩

end DOZZ.Proofs
