/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WardPsiPath

/-! # Ratio bounds and the root derivative of the rooted moment -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

theorem integrable_bpz_cut_part {γ r : ℝ} {ρ k₁ : ℂ → ℝ} {m₁ : Measure ℂ}
    (hρm : Measurable ρ) (hk₁ : Measurable k₁) (hρ0 : ∀ y, 0 ≤ ρ y) (hk₁0 : ∀ y, 0 ≤ k₁ y)
    (hI₁ : Integrable (fun y => ρ y * k₁ y * Real.exp (γ ^ 2 * bpzPin r y)) m₁) (x : ℂ) :
    Integrable (fun y => ρ y * k₁ y * bpzCutRootKernel γ r x y) m₁ :=
  (hI₁.mul_const (Real.exp (γ ^ 2 * r))).mono'
    ((hρm.mul hk₁).mul (continuous_bpzCutRootKernel_snd γ r x).measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      have hw : 0 ≤ ρ y * k₁ y := mul_nonneg (hρ0 y) (hk₁0 y)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (bpzCutRootKernel_pos γ r x y).le)]
      exact (mul_le_mul_of_nonneg_left (bpzCutRootKernel_le γ r x y) hw).trans_eq (by ring))

theorem integrable_bpz_lim_part {γ r δ : ℝ} {ρ k₂ : ℂ → ℝ} {m₂ : Measure ℂ} {x₀ : ℂ}
    (hρm : Measurable ρ) (hk₂ : Measurable k₂) (hρ1 : ∀ y, ρ y ≤ 1)
    (hk₂0 : ∀ y, 0 ≤ k₂ y) (hI₂ : Integrable (fun y => (1 - ρ y) * k₂ y) m₂)
    (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ) (hsep : ∀ y, ρ y < 1 → 2 * δ ≤ ‖x₀ - y‖)
    {x : ℂ} (hx : x ∈ Metric.ball x₀ δ) :
    Integrable (fun y => (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y) m₂ := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hxR : ‖x‖ ≤ ‖x₀‖ + δ := by linarith [norm_le_norm_add_norm_sub' x x₀]
  refine (hI₂.mul_const ((1 + (1 + (‖x₀‖ + δ)) / δ) ^ (γ ^ 2))).mono'
    (((measurable_const.sub hρm).mul hk₂).mul
      (continuous_bpzLimRootKernel_snd γ r x).measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hw : 0 ≤ (1 - ρ y) * k₂ y := mul_nonneg (by linarith [hρ1 y]) (hk₂0 y)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (bpzLimRootKernel_pos γ r x y).le)]
  rcases lt_or_eq_of_le (hρ1 y) with hy | hy
  · have hxy : δ ≤ ‖x - y‖ := by
      have h2 := norm_sub_norm_le (x₀ - y) (x₀ - x)
      rw [show x₀ - y - (x₀ - x) = x - y by ring, norm_sub_rev x₀ x] at h2
      linarith [hsep y hy]
    exact mul_le_mul_of_nonneg_left (bpzLimRootKernel_le γ r hδ hδr hxR hxy) hw
  · rw [hy]; simp

/-- The line derivative of the rooted moment, for abstract random measures. -/
theorem hasDerivAt_bpz_rooted_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γ r δ q : ℝ} {ρ k₁ k₂ : ℂ → ℝ} {m₁ m₂ : Ω → Measure ℂ} {x₀ v : ℂ}
    (hρm : Measurable ρ) (hk₁ : Measurable k₁) (hk₂ : Measurable k₂)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∀ y, ρ y ≤ 1) (hk₁0 : ∀ y, 0 ≤ k₁ y) (hk₂0 : ∀ y, 0 ≤ k₂ y)
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ)
    (hsep : ∀ y, ρ y < 1 → 2 * δ ≤ ‖x₀ - y‖)
    (hI₁ : ∀ᵐ ω ∂P, Integrable (fun y => ρ y * k₁ y * Real.exp (γ ^ 2 * bpzPin r y)) (m₁ ω))
    (hI₂ : ∀ᵐ ω ∂P, Integrable (fun y => (1 - ρ y) * k₂ y) (m₂ ω))
    (hatom : ∀ᵐ ω ∂P, m₁ ω {x₀} = 0)
    (hpos : ∀ᵐ ω ∂P, 0 < bpzRootedMixedReal γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω))
    (hmeas : ∀ t : ℝ, AEStronglyMeasurable
      (fun ω => bpzRootedMixedReal γ r ρ k₁ k₂ (x₀ + t • v) (m₁ ω) (m₂ ω)) P)
    (hmeasD : AEStronglyMeasurable
      (fun ω => bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω) v) P)
    (hint : Integrable (fun ω => bpzRootedMixedReal γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω) ^ (-q)) P) :
    HasDerivAt
      (fun t : ℝ => ∫ ω, bpzRootedMixedReal γ r ρ k₁ k₂ (x₀ + t • v) (m₁ ω) (m₂ ω) ^ (-q) ∂P)
      (∫ ω, -q * bpzRootedMixedReal γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω) ^ (-q - 1) *
        bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω) v ∂P) 0 := by
  let L : ℝ := max (γ ^ 2 * Real.exp r) (γ ^ 2 / δ)
  have hL : 0 ≤ L := le_max_of_le_left (by positivity)
  let J : ℂ → Ω → ℝ := fun x ω => bpzRootedMixedReal γ r ρ k₁ k₂ x (m₁ ω) (m₂ ω)
  let ε : ℝ := δ / (‖v‖ + 1)
  have hε0 : 0 < ε := by positivity
  have hball (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) ε) : x₀ + t • v ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hlt : |t| * ‖v‖ < ε * (‖v‖ + 1) := by
      rcases eq_or_ne ‖v‖ 0 with hv | hv
      · rw [hv, mul_zero]; positivity
      · nlinarith [norm_nonneg v]
    exact hlt.trans_eq (by dsimp [ε]; field_simp)
  have hsepB {x : ℂ} (hx : x ∈ Metric.ball x₀ δ) {y : ℂ} (hy : ρ y < 1) : δ ≤ ‖x - y‖ := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h2 := norm_sub_norm_le (x₀ - y) (x₀ - x)
    rw [show x₀ - y - (x₀ - x) = x - y by ring, norm_sub_rev x₀ x] at h2
    linarith [hsep y hy]
  have hlowK {a c d : ℝ} (ha : 0 < a) (hc : 0 < c) (h1 : |Real.log a - Real.log c| ≤ L * d) (hd : d ≤ δ) :
      Real.exp (-(L * δ)) * c ≤ a := by
    rw [← Real.exp_log ha, ← Real.exp_log hc, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (Real.log a - Real.log c), mul_le_mul_of_nonneg_left hd hL])
  have hlipK {a b c d d' η : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
      (h1 : |Real.log a - Real.log c| ≤ L * d) (h2 : |Real.log b - Real.log c| ≤ L * d')
      (h3 : |Real.log a - Real.log b| ≤ L * η) (hd : d ≤ δ) (hd' : d' ≤ δ) :
      |a - b| ≤ L * Real.exp (L * δ) * c * η := by
    have h := bpz_abs_exp_sub_exp_le (Real.log a) (Real.log b)
    rw [Real.exp_log ha, Real.exp_log hb] at h
    have hmax : Real.exp (max (Real.log a) (Real.log b)) ≤ Real.exp (L * δ) * c := by
      rw [← Real.exp_log hc, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (max_le
        (by linarith [le_abs_self (Real.log a - Real.log c), mul_le_mul_of_nonneg_left hd hL])
        (by linarith [le_abs_self (Real.log b - Real.log c), mul_le_mul_of_nonneg_left hd' hL]))
    exact (h.trans (mul_le_mul hmax h3 (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hc.le))).trans_eq (by ring)
  have hratio (ω : Ω)
      (hω₁ : Integrable (fun y => ρ y * k₁ y * Real.exp (γ ^ 2 * bpzPin r y)) (m₁ ω))
      (hω₂ : Integrable (fun y => (1 - ρ y) * k₂ y) (m₂ ω))
      {x x' : ℂ} (hx : x ∈ Metric.ball x₀ δ) (hx' : x' ∈ Metric.ball x₀ δ) :
      Real.exp (-(L * δ)) * J x₀ ω ≤ J x ω ∧
        |J x ω - J x' ω| ≤ L * Real.exp (L * δ) * J x₀ ω * ‖x - x'‖ := by
    have hx0 : x₀ ∈ Metric.ball x₀ δ := Metric.mem_ball_self hδ
    have hdx : ‖x - x₀‖ ≤ δ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx).le
    have hdx' : ‖x' - x₀‖ ≤ δ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx').le
    have hc := fun w => integrable_bpz_cut_part hρm hk₁ hρ0 hk₁0 hω₁ (r := r) (γ := γ) w
    have hl := fun w (hw : w ∈ Metric.ball x₀ δ) => integrable_bpz_lim_part (γ := γ) hρm hk₂ hρ1 hk₂0 hω₂ hδ hδr hsep hw
    have hcutL (a b y : ℂ) : |Real.log (bpzCutRootKernel γ r a y) - Real.log (bpzCutRootKernel γ r b y)| ≤ L * ‖a - b‖ :=
      (abs_log_bpzCutRootKernel_sub_le γ r y a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hlimL {a b y : ℂ} (ha : δ ≤ ‖a - y‖) (hb : δ ≤ ‖b - y‖) :
        |Real.log (bpzLimRootKernel γ r a y) - Real.log (bpzLimRootKernel γ r b y)| ≤ L * ‖a - b‖ :=
      (abs_log_bpzLimRootKernel_sub_le γ r hδ hδr ha hb).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    refine ⟨?_, ?_⟩
    · dsimp only [J]; unfold bpzRootedMixedReal
      rw [mul_add, ← integral_const_mul, ← integral_const_mul]
      refine add_le_add (integral_mono ((hc x₀).const_mul _) (hc x) fun y => ?_)
        (integral_mono ((hl x₀ hx0).const_mul _) (hl x hx) fun y => ?_)
      · linarith only [mul_le_mul_of_nonneg_left (hlowK (bpzCutRootKernel_pos γ r x y) (bpzCutRootKernel_pos γ r x₀ y)
          (hcutL x x₀ y) hdx) (mul_nonneg (hρ0 y) (hk₁0 y))]
      · rcases lt_or_eq_of_le (hρ1 y) with hy | hy
        · linarith only [mul_le_mul_of_nonneg_left (hlowK (bpzLimRootKernel_pos γ r x y) (bpzLimRootKernel_pos γ r x₀ y)
            (hlimL (hsepB hx hy) (hsepB hx0 hy)) hdx) (mul_nonneg (by linarith) (hk₂0 y))]
        · rw [hy]; simp
    · dsimp only [J]; unfold bpzRootedMixedReal
      rw [show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring,
        ← integral_sub (hc x) (hc x'), ← integral_sub (hl x hx) (hl x' hx')]
      refine (abs_add_le _ _).trans <| (add_le_add
        ((abs_integral_le_integral_abs).trans (integral_mono ((hc x).sub (hc x')).abs
          (((hc x₀).const_mul (L * Real.exp (L * δ))).mul_const ‖x - x'‖) fun y => by
          have hw := mul_nonneg (hρ0 y) (hk₁0 y)
          rw [← mul_sub, abs_mul, abs_of_nonneg hw]
          exact (mul_le_mul_of_nonneg_left (hlipK (bpzCutRootKernel_pos γ r x y) (bpzCutRootKernel_pos γ r x' y)
            (bpzCutRootKernel_pos γ r x₀ y) (hcutL x x₀ y) (hcutL x' x₀ y) (hcutL x x' y) hdx hdx') hw).trans_eq (by ring)))
        ((abs_integral_le_integral_abs).trans (integral_mono ((hl x hx).sub (hl x' hx')).abs
          (((hl x₀ hx0).const_mul (L * Real.exp (L * δ))).mul_const ‖x - x'‖) fun y => by
          rcases lt_or_eq_of_le (hρ1 y) with hy | hy
          · have hw := mul_nonneg (by linarith : 0 ≤ 1 - ρ y) (hk₂0 y)
            rw [← mul_sub, abs_mul, abs_of_nonneg hw]
            exact (mul_le_mul_of_nonneg_left (hlipK (bpzLimRootKernel_pos γ r x y) (bpzLimRootKernel_pos γ r x' y)
              (bpzLimRootKernel_pos γ r x₀ y) (hlimL (hsepB hx hy) (hsepB hx0 hy))
              (hlimL (hsepB hx' hy) (hsepB hx0 hy)) (hlimL (hsepB hx hy) (hsepB hx' hy)) hdx hdx') hw).trans_eq (by ring)
          · rw [hy]; simp))).trans_eq (by
          rw [integral_mul_const, integral_mul_const, integral_const_mul, integral_const_mul]; ring)
  have hrpowSub : ∀ {a b : ℝ}, 0 < a → 0 < b → |a ^ (-q) - b ^ (-q)| ≤ q * (min a b) ^ (-q - 1) * |a - b| := by
    intro a b ha hb
    wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm, min_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
    rw [min_eq_left hab]
    rcases hab.eq_or_lt with rfl | h
    · simp
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-q)) (fun t => -q * t ^ (-q - 1)) h
      (fun t ht => (Real.continuousAt_rpow_const t (-q) (Or.inl (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt)
      (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha ht.1).ne'))
    have hdiff : a ^ (-q) - b ^ (-q) = q * c ^ (-q - 1) * (b - a) := by
      have hba : b - a ≠ 0 := (sub_pos.mpr h).ne'; field_simp at hcd; linarith
    rw [hdiff, abs_of_nonneg (mul_nonneg (mul_nonneg hq (Real.rpow_nonneg (lt_trans ha hc.1).le _)) (sub_pos.mpr h).le),
      abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith)) hq) (sub_pos.mpr h).le
  let C : ℝ := q * Real.exp (L * δ * (q + 1)) * (L * Real.exp (L * δ)) * ‖v‖
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := P) (x₀ := (0 : ℝ))
    (s := Metric.ball (0 : ℝ) ε) (F := fun t ω => J (x₀ + t • v) ω ^ (-q))
    (F' := fun ω => -q * J x₀ ω ^ (-q - 1) * bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω) v)
    (bound := fun ω => C * J x₀ ω ^ (-q)) (Metric.ball_mem_nhds 0 hε0)
    (Eventually.of_forall fun t => ((hmeas t).aemeasurable.pow_const (-q)).aestronglyMeasurable)
    (by simpa [zero_smul, add_zero] using hint)
    ((((by simpa [zero_smul, add_zero] using hmeas 0 : AEStronglyMeasurable (J x₀) P).aemeasurable.pow_const _).aestronglyMeasurable.const_mul (-q)).mul hmeasD)
    ?_ (hint.const_mul C) ?_).2
  · filter_upwards [hI₁, hI₂, hpos] with ω hω₁ hω₂ hω₀
    refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
    obtain ⟨hlow, hlip⟩ := hratio ω hω₁ hω₂ (hball t ht) (hball t' ht')
    obtain ⟨hlow', -⟩ := hratio ω hω₁ hω₂ (hball t' ht') (hball t' ht')
    have ha : 0 < J (x₀ + t • v) ω := lt_of_lt_of_le (by positivity) hlow
    have hb : 0 < J (x₀ + t' • v) ω := lt_of_lt_of_le (by positivity) hlow'
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hω₀.le _))]
    have hsplit : (Real.exp (-(L * δ)) * J x₀ ω) ^ (-q - 1) = Real.exp (L * δ * (q + 1)) * J x₀ ω ^ (-q - 1) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hω₀.le, ← Real.exp_mul]; congr 2; ring
    rw [show ‖x₀ + t • v - (x₀ + t' • v)‖ = |t - t'| * ‖v‖ by
      rw [show x₀ + t • v - (x₀ + t' • v) = (t - t') • v by rw [sub_smul]; ring, norm_smul, Real.norm_eq_abs]] at hlip
    have hJq : J x₀ ω ^ (-q - 1) * J x₀ ω = J x₀ ω ^ (-q) := by rw [← Real.rpow_add_one hω₀.ne']; ring_nf
    calc |J (x₀ + t • v) ω ^ (-q) - J (x₀ + t' • v) ω ^ (-q)|
        ≤ q * (min (J (x₀ + t • v) ω) (J (x₀ + t' • v) ω)) ^ (-q - 1) * |J (x₀ + t • v) ω - J (x₀ + t' • v) ω| := hrpowSub ha hb
      _ ≤ q * (Real.exp (L * δ * (q + 1)) * J x₀ ω ^ (-q - 1)) * (L * Real.exp (L * δ) * J x₀ ω * (|t - t'| * ‖v‖)) := by
          rw [← hsplit]; gcongr; exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_min hlow hlow') (by linarith)
      _ = C * J x₀ ω ^ (-q) * |t - t'| := by dsimp [C]; rw [← hJq]; ring
  · filter_upwards [hI₁, hI₂, hatom, hpos] with ω hω₁ hω₂ hωa hω₀
    have hcomp := (hasFDerivAt_bpzRootedMixedReal hρm hk₁ hk₂ hρ0 hρ1 hk₁0 hk₂0 hω₁ hω₂ hωa hδ hδr hsep).comp_hasDerivAt_of_eq
      (0 : ℝ) (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀) (by simp)
    refine (hcomp.rpow_const (p := -q) (Or.inl (by simpa [Function.comp_def] using hω₀.ne'))).congr_deriv ?_
    show (bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (m₁ ω) (m₂ ω)) v * -q *
        bpzRootedMixedReal γ r ρ k₁ k₂ (x₀ + (0 : ℝ) • v) (m₁ ω) (m₂ ω) ^ (-q - 1) = _
    rw [zero_smul, add_zero]; ring

end DOZZ.Proofs
