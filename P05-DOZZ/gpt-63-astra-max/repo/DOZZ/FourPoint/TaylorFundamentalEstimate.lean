/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.TaylorIntermediate
public import DOZZ.FourPoint.TwoRootedExponents

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! The annular absolute Jensen kernel with the corrected radial exponent. -/

/-- On the origin annulus with the moving root separated by half its inner radius,
the precise squared-denominator kernel is bounded by the power κ-4. -/
theorem gammaHalf_annular_kernel_bound
    (γ α₁ α₂ α₃ : ℝ) (hγ : 0 < γ) (z x : ℂ) (hx : ‖x‖ ≤ 1 / 2)
    (hxpos : 0 < ‖x‖) (hz : ‖z‖ ≤ ‖x‖ / 2) :
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (|γ * α₂| + |γ ^ 2 / 2 - 2|)) *
        ENNReal.ofReal (‖x‖ ^ (γ * (Q γ - α₁) - 4)) := by
  have hn : normPlus x = 1 := max_eq_left (by linarith)
  have hlow : ‖x‖ / 2 ≤ ‖x - z‖ := by
    have hh := norm_sub_norm_le x z
    linarith only [hh, hz]
  have hlow1 : 1 / 2 ≤ ‖x - 1‖ := by
    have hh := norm_sub_norm_le 1 x
    rw [norm_one, norm_sub_rev] at hh
    linarith only [hh, hx]
  have htail : ‖x - 1‖ ^ (-γ * α₂) ≤ (2 : ℝ) ^ |γ * α₂| := by
    simpa only [neg_mul, abs_neg] using coulombWeight_rpow_le
      (by norm_num) (by norm_num; exact hlow1) (by
        have hh := norm_sub_le x 1
        rw [norm_one] at hh
        linarith only [hh, hx]) (-γ * α₂)
  rw [← ENNReal.ofReal_mul (by positivity)]
  conv_lhs => rhs; equals ‖x - z‖ ^ (γ ^ 2 / 2 - 2) * ‖x‖ ^ (-γ * α₁) * ‖x - 1‖ ^ (-γ * α₂) =>
    unfold gammaHalfKernel
    rw [hn, Real.one_rpow, mul_one, Real.rpow_sub ((by positivity : 0 < ‖x‖ / 2).trans_le hlow), Real.rpow_two,
      neg_mul γ α₁, neg_mul γ α₂, Real.rpow_neg hxpos.le, Real.rpow_neg (lt_of_lt_of_le (by norm_num) hlow1).le]
    field_simp
  apply ENNReal.ofReal_le_ofReal
  refine le_of_le_of_eq (mul_le_mul
    (mul_le_mul_of_nonneg_right (rpow_distance_comparison ‖x - z‖ _ 2
      (γ ^ 2 / 2 - 2) |γ ^ 2 / 2 - 2| hxpos (by norm_num) hlow (by
        have hh := norm_sub_le x z
        linarith only [hh, hz, hxpos])
      (neg_abs_le _) (le_abs_self _)) (Real.rpow_nonneg (norm_nonneg x) _)) htail
    (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)) ?_
  rw [show (2 : ℝ) ^ (|γ * α₂| + |γ ^ 2 / 2 - 2|) =
    2 ^ |γ * α₂| * 2 ^ |γ ^ 2 / 2 - 2| from Real.rpow_add (by norm_num) _ _]
  conv_rhs => arg 2; arg 2; equals γ ^ 2 / 2 - 2 + -γ * α₁ =>
    symm
    unfold Q
    field_simp [hγ.ne']
    ring
  rw [Real.rpow_add hxpos]
  ring

/-! The supplied-GMC annular contribution with the literal κ-2 radial gain. -/

/-- The annular Taylor contribution, uniformly before the moving root and inner radius. -/
theorem twoRooted_annular_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (hp : 0 ≤ p) (hα : γ / 2 < α₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      ∀ z : ℂ, ‖z‖ ≤ ρ / 2 →
        gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z
          (Metric.ball 0 (1 / 2) \ Metric.ball 0 ρ) ≤
            ENNReal.ofReal (C * ρ ^ (γ * (Q γ - α₁) - 2)) := by
  let a := γ * (Q γ - α₁) - 4
  obtain ⟨C₀, hC₀, hsp⟩ := twoRooted_annular_spatial_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hp
  obtain ⟨C₁, hC₁, htail⟩ := planar_radial_tail_bound a (by
    rw [show a = γ ^ 2 / 2 - γ * α₁ - 2 by
      dsimp only [a]
      unfold Q
      field_simp [hγ.ne']
      ring]
    nlinarith only [hα, hγ])
  let k := (2 : ℝ) ^ (|γ * α₂| + |γ ^ 2 / 2 - 2|)
  refine ⟨(C₀ * k * C₁), by positivity, ?_⟩
  intro ρ hρ hρ2 z hz
  let B : Set ℂ := Metric.ball 0 (1 / 2) \ Metric.ball 0 ρ
  have hB : MeasurableSet B := measurableSet_ball.diff measurableSet_ball
  have hunit (x : ℂ) (hx : x ∈ B) := (show ‖x‖ < 1 / 2 by simpa using hx.1).le
  have hpoint (x : ℂ) (hx : x ∈ B) :
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) ≤
        ENNReal.ofReal k * ENNReal.ofReal (‖x‖ ^ a) := by
    have hxr : ρ ≤ ‖x‖ := by
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hx.2
    exact gammaHalf_annular_kernel_bound γ α₁ α₂ α₃ hγ z x (hunit x hx)
      (hρ.trans_le hxr) (by linarith)
  have hkernel : (∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2)) ≤
      ENNReal.ofReal k * (∫⁻ x : ℂ in (Metric.ball 0 ρ)ᶜ, ENNReal.ofReal (‖x‖ ^ a)) := by
    refine le_trans (setLIntegral_mono' hB hpoint) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (lintegral_mono_set (fun x hx => hx.2))
  refine le_trans ((hsp z (by linarith) B hB hunit).trans (mul_le_mul' le_rfl hkernel)) ?_
  refine le_of_le_of_eq (mul_le_mul' le_rfl (mul_le_mul' le_rfl (htail ρ hρ))) ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC₀.le]
  grind

/-! Absolute one-root Jensen kernel near the moving root. -/

/-- Away from the origin, the near-root kernel keeps its integrable radial power γ²/2-2. -/
theorem gammaHalf_near_kernel_bound
    (γ α₁ α₂ α₃ : ℝ) (_hγ : 0 < γ) (z x : ℂ) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4)
    (hnear : ‖x - z‖ ≤ ‖z‖ / 2) :
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (|γ * α₁| + |γ * α₂|) * ‖z‖ ^ (-γ * α₁)) *
        ENNReal.ofReal (‖x - z‖ ^ (γ ^ 2 / 2 - 2)) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hxlow : ‖z‖ / 2 ≤ ‖x‖ := by
    have hh := norm_sub_norm_le z x
    rw [norm_sub_rev] at hh
    linarith only [hh, hnear]
  have hxhigh : ‖x‖ ≤ 2 * ‖z‖ := by
    have hh := norm_sub_norm_le x z
    linarith only [hh, hnear, hzpos]
  have hxpos : 0 < ‖x‖ := (by positivity : 0 < ‖z‖ / 2).trans_le hxlow
  have hxhalf : ‖x‖ ≤ 1 / 2 := by linarith
  have hn : normPlus x = 1 := max_eq_left (by linarith)
  have hlow1 : 1 / 2 ≤ ‖x - 1‖ := by
    have hh := norm_sub_norm_le 1 x
    rw [norm_one, norm_sub_rev] at hh
    linarith only [hh, hxhalf]
  by_cases hxz : x = z
  · subst x
    simp
  have htail : ‖x - 1‖ ^ (-γ * α₂) ≤ 2 ^ |γ * α₂| := by
    simpa only [neg_mul, abs_neg] using coulombWeight_rpow_le
      (by norm_num) (by norm_num; exact hlow1) (by
        have hh := norm_sub_le x (1 : ℂ)
        rw [norm_one] at hh
        linarith only [hh, hxhalf]) (-γ * α₂)
  have hprod := mul_le_mul
    (mul_le_mul_of_nonneg_left (rpow_distance_comparison _ ‖z‖ 2 (-γ * α₁) |γ * α₁|
      hzpos (by norm_num) hxlow hxhigh (by grind)
      (by grind)) (Real.rpow_nonneg (norm_nonneg (x - z)) (γ ^ 2 / 2 - 2))) htail
    (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (|γ * α₁| + |γ * α₂|) * ‖z‖ ^ (-γ * α₁))]
  conv_lhs => rhs; equals ‖x - z‖ ^ (γ ^ 2 / 2 - 2) * ‖x‖ ^ (-γ * α₁) * ‖x - 1‖ ^ (-γ * α₂) =>
    unfold gammaHalfKernel
    rw [hn, Real.one_rpow, mul_one, Real.rpow_sub (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)), Real.rpow_two,
      neg_mul γ α₁, neg_mul γ α₂, Real.rpow_neg hxpos.le, Real.rpow_neg (lt_of_lt_of_le (by norm_num) hlow1).le]
    field_simp
  apply ENNReal.ofReal_le_ofReal
  refine le_of_le_of_eq hprod ?_
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring

/-! The near-root positive Taylor contribution from weighted Jensen and one insertion. -/

/-! The source optimized intermediate-region exponent with its actual supplied-GMC estimate. -/

/-- Optimize the positive order inside the moment range, while retaining the original
inverse order p+2 in the actual positive Taylor square. -/
theorem twoRooted_intermediate_optimized_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hγsq : 2 < γ ^ 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p q : ℝ) (hα₁ : γ / 2 < α₁) (hα₁2 : α₁ < 2 / γ)
    (hp : 0 ≤ p) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 →
      ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ d : ℝ, 0 < d →
        gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z
          (Metric.ball 0 ρ \ Metric.ball z d) ≤
            ENNReal.ofReal (C * (d⁻¹) ^ 2 * ρ ^ ((γ / 2 + Q γ - α₁) ^ 2 / (2 * q))) := by
  let s := (γ / 2 + Q γ - α₁) / (γ * q)
  obtain ⟨hs, hs2, hrange, hopt⟩ := twoRooted_optimized_order γ α₁ q hγ hγ2 hγsq hα₁ hα₁2 hq
  obtain ⟨C, hC, hbound⟩ := twoRooted_intermediate_physical_bound P X hX γ hγ hγ2 M hM
    α₁ α₂ α₃ p s q (by unfold Q; linarith only [hα₁2, hγ]) hp hs hs2.le hq hrange
  have heq : (γ ^ 2 / 2) * s + (γ * (Q γ - α₁) * (q * s) - γ ^ 2 * (q * s) ^ 2 / 2) / q =
      (γ / 2 + Q γ - α₁) ^ 2 / (2 * q) := by
    trans γ * (Q γ - α₁ + γ / 2) * s - γ ^ 2 * q * s ^ 2 / 2
    · field_simp; ring
    exact hopt
  rw [heq] at hbound
  grind

/-! A single radius for all Taylor regions and their common strict power gain. -/

/-- The source's three scales are simultaneously valid below one positive radius. -/
theorem taylor_small_scales (δ ε : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      0 < r ^ (1 - δ) ∧ r ^ (1 - δ) ≤ 1 / 4 ∧
        r ≤ r ^ (1 - δ) / 2 ∧ 0 < r ^ (1 + ε) ∧ r ^ (1 + ε) ≤ r / 2 := by
  have hlim (a : ℝ) (ha : 0 < a) : Tendsto (fun r : ℝ => r ^ a) (nhds 0) (nhds 0) := by
    simpa [Real.zero_rpow ha.ne'] using (Real.continuous_rpow_const ha.le).continuousAt.tendsto (x := 0)
  have hs : ∀ᶠ r : ℝ in nhds 0,
      r ^ δ < 1 / 2 ∧ r ^ ε < 1 / 2 ∧ r ^ (1 - δ) < 1 / 4 := by
    filter_upwards [(hlim δ hδ).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (hlim ε hε).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (hlim (1 - δ) (sub_pos.mpr hδ1)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with r h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨R, hR, hsmall⟩ := Metric.eventually_nhds_iff.mp hs
  refine ⟨min (R / 2) (1 / 4), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
  intro r hr hrr
  have hrR : dist r 0 < R := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]
    have hh := hrr.trans (min_le_left _ _)
    linarith only [hh, hR]
  obtain ⟨h1, h2, h3⟩ := hsmall hrR
  have hρ : 0 < r ^ (1 - δ) := Real.rpow_pos_of_pos hr _
  have heq : r = r ^ (1 - δ) * r ^ δ := by
    rw [← Real.rpow_add hr, sub_add_cancel, Real.rpow_one]
  refine ⟨hρ, h3.le, ?_, Real.rpow_pos_of_pos hr _, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left h1.le hρ.le
    linarith
  · rw [Real.rpow_add hr, Real.rpow_one]
    have hh := mul_le_mul_of_nonneg_left h2.le hr.le
    linarith

/-- Reducing an available strict gain also leaves room for the one-root near-disk gain. -/
theorem taylor_common_gain (γ κ δ ε η d W q : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hη : 0 < η) (hηκ : η < 2 - κ)
    (hηd : η ≤ δ * d) (hmid : κ - 2 + η ≤ -2 - 2 * ε + (1 - δ) * W / (2 * q)) :
    ∃ η' : ℝ, 0 < η' ∧ η' < 2 - κ ∧ η' ≤ δ * d ∧
      η' ≤ ε * γ ^ 2 / 2 ∧ κ - 2 + η' ≤ -2 - 2 * ε + (1 - δ) * W / (2 * q) := by
  let η' := min η (ε * γ ^ 2 / 4)
  have hpos : 0 < ε * γ ^ 2 / 4 := by positivity
  have hl : η' ≤ η := min_le_left _ _
  have hr : η' ≤ ε * γ ^ 2 / 4 := min_le_right _ _
  exact ⟨η', lt_min hη hpos, hl.trans_lt hηκ, hl.trans hηd,
    by linarith, by linarith⟩

/-! Transporting the three actual regional radius powers to one Taylor power. -/

/-- The annular, optimized intermediate and near-root physical powers share a strict gain. -/
theorem taylor_regional_powers (γ α δ ε η W q r : ℝ)
    (hγ : 0 < γ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hηd : η ≤ δ * (γ * (α - γ / 2)))
    (hηnear : η ≤ ε * γ ^ 2 / 2)
    (hmid : γ * (Q γ - α) - 2 + η ≤ -2 - 2 * ε + (1 - δ) * W / (2 * q)) :
    (r ^ (1 - δ)) ^ (γ * (Q γ - α) - 2) ≤ r ^ (γ * (Q γ - α) - 2 + η) ∧
    ((r ^ (1 + ε))⁻¹) ^ 2 * (r ^ (1 - δ)) ^ (W / (2 * q)) ≤
      r ^ (γ * (Q γ - α) - 2 + η) ∧
    r ^ (-γ * α) * (r ^ (1 + ε)) ^ (γ ^ 2 / 2) ≤
      r ^ (γ * (Q γ - α) - 2 + η) := by
  have hκ : γ * (Q γ - α) - 2 = γ ^ 2 / 2 - γ * α := by
    unfold Q
    field_simp [hγ.ne']
    ring
  have hmono (a b : ℝ) (hab : a ≤ b) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 hab
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_mul hr.le]
    apply hmono
    rw [hκ]
    linarith
  · have heq : ((r ^ (1 + ε))⁻¹) ^ 2 * (r ^ (1 - δ)) ^ (W / (2 * q)) =
        r ^ (-2 - 2 * ε + (1 - δ) * W / (2 * q)) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (Real.rpow_nonneg hr.le _),
        ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      congr 1
      ring
    rw [heq]
    exact hmono _ _ hmid
  · rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    grind

/-! Local freezing from the separated retained-mass comparison and sharp ball moments. -/

/-- Localized freezing, with the constant uniform over centers in a compact set (used in
[KRV, §9.2]). It implies the unbounded form [KRV, (freezingannulus)]. -/
theorem freezing_annulus_negative_moment_local {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ α p R : ℝ) (K : Set ℂ) (hK : IsCompact K)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hX : IsEquatorGFF P X)
    (hGMC : IsGMCOf P X γ M) (hR : 0 < R)
    (hα : Q γ < α) (hp : 0 < p) (hthreshold : α - Q γ < γ * p) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        (∫⁻ ω, ENNReal.rpow (freezingAnnulusMassLocal γ α (M ω) z ε R) (-p) ∂P) ≤
          ENNReal.ofReal (C * ε ^ ((α - Q γ) ^ 2 / 2)) := by
  have _hPositiveOrder := hp
  let a : ℝ := (α - Q γ) / γ
  let b := p - a
  have ha := div_pos (sub_pos.mpr hα) hγ
  have hb := sub_pos.mpr ((div_lt_iff₀ hγ).mpr (by simpa [mul_comm] using hthreshold))
  have hQ : 0 < Q γ := by
    exact add_pos (div_pos (by norm_num) hγ) (div_pos hγ (by norm_num))
  have hγα : 0 < γ * α := mul_pos hγ (hQ.trans hα)
  let t := min (R / 2) (1 / 8)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have htR : t ≤ R / 2 := min_le_left _ _
  have ht8 : t ≤ 1 / 8 := min_le_right _ _
  obtain ⟨B, hB, hnorm⟩ := hK.isBounded.exists_pos_norm_le
  let L := B + 1
  have hL : 0 ≤ L := by positivity
  let K' : Set ℂ := Metric.closedBall 0 L
  have hK' : IsCompact K' := isCompact_closedBall _ _
  have hbulk : 0 < 4 / γ ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hγ)
  obtain ⟨Ca, hCa, hMa⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ₂ M hGMC
    (-a) ((neg_nonpos.mpr ha.le).trans_lt hbulk) K' hK'
  obtain ⟨Cb, hCb, hMb⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ₂ M hGMC
    (-b) ((neg_nonpos.mpr hb.le).trans_lt hbulk) K' hK'
  let ξa : ℝ := γ * Q γ * (-a) - γ ^ 2 * (-a) ^ 2 / 2
  let ξb : ℝ := γ * Q γ * (-b) - γ ^ 2 * (-b) ^ 2 / 2
  let k := Real.exp (γ ^ 2 *
    max 0 (Real.log (1 / (t / 2)) + gmcCircleChartRemainder L) / 2 *
      ((a + b) ^ 2 + a + b))
  let C := 4 ^ (γ * α * a) * (2 * t) ^ (γ * α * b) * k *
    Ca * (1 / 2) ^ ξa * Cb * (t / 8) ^ ξb
  refine ⟨C, t / 32, (by positivity), by positivity, ?_⟩
  intro z hz ε hε hεt
  let u := z + (3 * ε : ℝ)
  let v := z + (t : ℂ)
  have huL : ‖u‖ + ε / 2 ≤ L := by linarith only [(by
                                   have hh := norm_add_le z ((3 * ε : ℝ) : ℂ)
                                   rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hh
                                   exact hh.trans (add_le_add (hnorm z hz) le_rfl)), hεt, ht8]
  have hvL : ‖v‖ + t / 8 ≤ L := by linarith only [(by
                                   have hh := norm_add_le z t
                                   rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.le] at hh
                                   exact hh.trans (add_le_add (hnorm z hz) le_rfl)), ht8]
  have hma := (hMa u (by
    change _ ≤ L
    rw [dist_zero_right]
    linarith only [huL, hε]) (ε / 2) (by positivity) (by linarith)).2
  have hmb := (hMb v (by
    change _ ≤ L
    rw [dist_zero_right]
    linarith only [hvL, ht]) (t / 8) (by positivity) (by linarith)).2
  have hjoint := joint_retained_annuli_inverse_bound P X hX γ hγ hγ₂ M hGMC
    u v (ε / 2) (t / 8) L (t / 2) a b (by positivity) (by positivity) (by linarith) (by linarith)
    hL (by positivity) huL hvL (freezing_disk_separation z ε t hε hεt) ha.le hb.le
  have hlowerA (ω : Ω) : ENNReal.ofReal ((4 * ε) ^ (-(γ * α))) *
      M ω (Metric.ball u (ε / 2)) ≤ freezingAnnulusMassLocal γ α (M ω) z ε R := by
    apply freezing_retained_lower_bound
      γ α ε R _ _ z u _
      (freezing_inner_disk z ε t R hε hεt htR)
    intro x hx
    obtain ⟨hl, hu⟩ := retained_disk_radial_bounds z _ _
      (by positivity) x hx
    exact Real.rpow_le_rpow_of_nonpos (by linarith)
      (by linarith) (neg_nonpos.mpr hγα.le)
  have hlowerB (ω : Ω) : ENNReal.ofReal ((2 * t) ^ (-(γ * α))) *
      M ω (Metric.ball v (t / 8)) ≤ freezingAnnulusMassLocal γ α (M ω) z ε R := by
    apply freezing_retained_lower_bound
      γ α ε R _ _ z v _
      (freezing_outer_disk z ε t R hε hεt htR)
    intro x hx
    obtain ⟨hl, hu⟩ := retained_disk_radial_bounds z t _ ht.le x hx
    exact Real.rpow_le_rpow_of_nonpos (by linarith)
      (by linarith) (neg_nonpos.mpr hγα.le)
  have hfinite (ω : Ω) (D : Set ℂ) : M ω D ≠ ⊤ := by
    let _ := hGMC.1 ω
    exact measure_ne_top _ _
  have halloc := retained_moment_allocation P
    (fun ω => freezingAnnulusMassLocal γ α (M ω) z ε R)
    (M · (Metric.ball u (ε / 2))) (M · (Metric.ball v (t / 8)))
    (hfinite · _) (hfinite · _)
    ((4 * ε) ^ (-(γ * α))) ((2 * t) ^ (-(γ * α))) a b
    (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
    ha.le hb.le hlowerA hlowerB
  rw [show a + b = p by ring] at halloc
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at halloc
  conv at halloc => rhs; lhs; rhs; lhs; rhs; ring
  conv at halloc => rhs; lhs; rhs; rhs; rhs; ring
  have htotal := halloc.trans (mul_le_mul' le_rfl hjoint)
  have hscale :
      ((4 * ε) ^ (γ * α * a) * (2 * t) ^ (γ * α * b)) * k *
        (Ca * (ε / 2) ^ ξa) * (Cb * (t / 8) ^ ξb) =
      C * ε ^ ((α - Q γ) ^ 2 / 2) := by
    conv_lhs => lhs; rhs; rhs; lhs; ring
    rw [Real.mul_rpow (by norm_num) hε.le, Real.mul_rpow hε.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    conv_rhs => arg 2; arg 2; equals γ * α * a + ξa =>
      symm
      dsimp only [ξa, a]
      field_simp
      ring
    rw [Real.rpow_add hε]
    ring
  convert htotal.trans (mul_le_mul' le_rfl
    (mul_le_mul' (mul_le_mul' le_rfl hma) hmb)) using 1
  change ENNReal.ofReal (C * ε ^ ((α - Q γ) ^ 2 / 2)) =
    ENNReal.ofReal ((4 * ε) ^ (γ * α * a) * (2 * t) ^ (γ * α * b)) *
      (ENNReal.ofReal k * ENNReal.ofReal (Ca * (ε / 2) ^ ξa) *
        ENNReal.ofReal (Cb * (t / 8) ^ ξb))
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (4 * ε) ^ (γ * α * a) *
      (2 * t) ^ (γ * α * b)), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), hscale]

/-! The positive fundamental estimate on the actual supplied GMC, with a strict Taylor gain. -/

/-- [KRV, (fundest)] with the analytic estimates of all regions proved. The near-root estimate
follows from full-mass weighted Jensen and the one-root identity rather than a local-mass inverse.
Every constant is chosen before the moving root. -/
theorem twoRooted_fundamental_estimate
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hγsq : 2 < γ ^ 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (hα₁ : γ / 2 < α₁) (hα₁2 : α₁ < 2 / γ) (hp : 0 ≤ p) :
    ∃ η C r₀ : ℝ, 0 < η ∧ 0 < C ∧ 0 < r₀ ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r₀ →
        gammaHalfTwoRootedMajorant P M γ α₁ α₂ α₃ p z ≤
          ENNReal.ofReal (C * ‖z‖ ^ (γ * (Q γ - α₁) - 2 + η)) := by
  /- A uniform near-root bound for the actual supplied GMC. The same fixed disk controls the
inserted inverse moment; the planar radial exponent exceeds -2 for every positive gamma. -/
  have twoRooted_near_bound :
      ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 →
        ∀ d : ℝ, 0 < d → d ≤ ‖z‖ / 2 →
          gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z (Metric.ball z d) ≤
            ENNReal.ofReal (C * ‖z‖ ^ (-γ * α₁) * d ^ (γ ^ 2 / 2)) := by
    obtain ⟨C₀, hC₀, hsp⟩ := twoRooted_annular_spatial_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hp
    obtain ⟨C₁, hC₁, hball⟩ := planar_radial_ball_bound (γ ^ 2 / 2 - 2)
      (by nlinarith)
    let k := (2 : ℝ) ^ (|γ * α₁| + |γ * α₂|)
    refine ⟨(C₀ * k * C₁), by positivity, ?_⟩
    intro z hz hz4 d hd hdsmall
    have hnear (x : ℂ) (hx : x ∈ Metric.ball z d) :=
      (show ‖x - z‖ < d by simpa [Metric.mem_ball, dist_eq_norm] using hx).le.trans hdsmall
    have hunit (x : ℂ) (hx : x ∈ Metric.ball z d) : ‖x‖ ≤ 1 / 2 := by
      linarith only [(norm_sub_norm_le x z), (hnear x hx), hz4]
    have hkernel : (∫⁻ x in Metric.ball z d, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2)) ≤
        ENNReal.ofReal (k * ‖z‖ ^ (-γ * α₁)) * ENNReal.ofReal (C₁ * d ^ (γ ^ 2 / 2)) := by
      refine le_trans (setLIntegral_mono' measurableSet_ball (fun x hx => gammaHalf_near_kernel_bound
        γ α₁ α₂ α₃ hγ z x hz hz4 (hnear x hx))) ?_
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top ▸ mul_le_mul' le_rfl (by simpa using hball z d hd)
    refine le_of_le_of_eq ((hsp z hz4 _ measurableSet_ball hunit).trans (mul_le_mul' le_rfl hkernel)) ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC₀.le]
    grind
  let κ : ℝ := γ * (Q γ - α₁)
  let W : ℝ := (γ / 2 + Q γ - α₁) ^ 2
  obtain ⟨q, δ, ε, η₀, hq, hδ, hδ1, hε, hη₀, hηκ₀, hηd₀, _, hmid₀⟩ :=
    twoRooted_region_parameters γ α₁ hγ hγsq hα₁ hα₁2
  obtain ⟨η, hη, hηκ, hηd, hηnear, hmid⟩ := taylor_common_gain
    γ κ δ ε η₀ _ W q hγ hε hη₀ hηκ₀ hηd₀ hmid₀
  obtain ⟨r₀, hr₀, hr₀4, hscale⟩ := taylor_small_scales δ ε hδ hδ1 hε
  obtain ⟨Ce, hCe, he⟩ := twoRooted_exterior_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hp
  obtain ⟨Ca, hCa, ha⟩ := twoRooted_annular_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hp hα₁
  obtain ⟨Cs, hCs, hs⟩ := twoRooted_intermediate_optimized_bound P X hX γ hγ hγ2 hγsq M hM
    α₁ α₂ α₃ p q hα₁ hα₁2 hp hq
  obtain ⟨Cn, hCn, hn⟩ := twoRooted_near_bound
  refine ⟨η, (16 * (Ce + Ca + Cs + Cn)), r₀, hη, by positivity, hr₀, ?_⟩
  intro z hz hzr
  have hr := norm_pos_iff.mpr hz
  have hr4 := hzr.trans hr₀4
  have hr1 : ‖z‖ ≤ 1 := hr4.trans (by norm_num)
  let ρ : ℝ := ‖z‖ ^ (1 - δ)
  let d : ℝ := ‖z‖ ^ (1 + ε)
  obtain ⟨hρ, hρ4, hzrhalf, hd, hdrhalf⟩ := hscale _ hr hzr
  have hzrρ : ‖z‖ ≤ ρ := by linarith
  let B := ![(Metric.ball 0 (1 / 2))ᶜ,
    Metric.ball 0 (1 / 2) \ Metric.ball 0 ρ,
    Metric.ball 0 ρ \ Metric.ball z d, Metric.ball z d]
  have hcover : ⋃ i, B i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rw [Set.mem_iUnion]
    by_cases hx : x ∈ Metric.ball z d
    · exact ⟨3, hx⟩
    by_cases hxρ : x ∈ Metric.ball 0 ρ
    · exact ⟨2, hxρ, hx⟩
    by_cases hxhalf : x ∈ Metric.ball 0 (1 / 2)
    · exact ⟨1, hxhalf, hxρ⟩
    · exact ⟨0, hxhalf⟩
  let E : ℝ := κ - 2 + η
  have hpow : 1 ≤ ‖z‖ ^ E := by
    have hE : E ≤ 0 := by linarith only [hηκ]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hr hr1 hE
  obtain ⟨hpa, hps, hpn⟩ := taylor_regional_powers γ α₁ δ ε η W q _ hγ hr hr1 hηd hηnear hmid
  have hregions (i : Fin 4) :
      gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z (B i) ≤
        ENNReal.ofReal ((![Ce, Ca, Cs, Cn]) i * ‖z‖ ^ E) := by
    fin_cases i
    · exact (he z hr4).trans (ENNReal.ofReal_le_ofReal (by
        bound))
    · exact (ha ρ hρ (hρ4.trans (by norm_num)) z hzrhalf).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpa hCa.le))
    · exact (hs ρ hρ hρ4 z hzrρ d hd).trans (ENNReal.ofReal_le_ofReal (by
        change Cs * (d⁻¹) ^ 2 * ρ ^ (W / (2 * q)) ≤ Cs * ‖z‖ ^ E
        refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hps hCs.le)
        ring))
    · exact (hn z hz hr4 d hd hdrhalf).trans (ENNReal.ofReal_le_ofReal (by
        change _ ≤ Cn * _
        refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hpn hCn.le)
        ring))
  refine le_of_le_of_eq ((twoRooted_region_cover P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p z B ?_ hcover).trans
    (mul_le_mul' le_rfl (Finset.sum_le_sum (fun i _ => hregions i)))) ?_
  · intro i
    fin_cases i
    · exact measurableSet_ball.compl
    · exact measurableSet_ball.diff measurableSet_ball
    · exact measurableSet_ball.diff measurableSet_ball
    · exact measurableSet_ball
  rw [Fin.sum_univ_four]
  change 16 * (ENNReal.ofReal (Ce * ‖z‖ ^ E) + ENNReal.ofReal (Ca * ‖z‖ ^ E) +
    ENNReal.ofReal (Cs * ‖z‖ ^ E) + ENNReal.ofReal (Cn * ‖z‖ ^ E)) = _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show 16 = ENNReal.ofReal 16 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
  congr 1
  ring

/-! Proof of the literal two-rooted Taylor little-o statement
`DOZZ.gammaHalf_twoRooted_Taylor_is_littleO` on the corrected strict domain. -/

theorem gammaHalf_twoRooted_Taylor_is_littleO {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hγsq : 2 < γ ^ 2)
    (hα₁ : γ / 2 < α₁) (hα₁₂ : α₁ < 2 / γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    IsComplexLittleOAtZero (γ * (Q γ - α₁))
      (gammaHalfTwoRootedTerm P M γ α₁ α₂ α₃
        ((α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ)) := by
  have _hsource_charges : α₂ < Q γ ∧ α₃ < Q γ := ⟨hα₂, hα₃⟩
  let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
  obtain ⟨η, C, r, hη, hC, hr, hI⟩ := twoRooted_fundamental_estimate
    P X hX γ hγ hγ₂ hγsq M hM α₁ α₂ α₃ p hα₁ hα₁₂ (div_pos (by linarith) hγ).le
  obtain ⟨_, hκ, _⟩ := twoRooted_time_exponent γ α₁ hγ hγsq hα₁ hα₁₂
  exact twoRooted_littleO_of_majorant P M γ α₁ α₂ α₃ p
    _ η C r hκ hη hC.le hr hI

end DOZZ.Proofs
