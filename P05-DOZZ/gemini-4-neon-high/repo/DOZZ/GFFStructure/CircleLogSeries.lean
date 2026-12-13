/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.CirclePotential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Integrated logarithmic circle series -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Interval

namespace DOZZ.Proofs

/-- Fourier coefficient in the clipped circle potential `DOZZ.circleLogPotential`. -/
noncomputable def circleLogSeriesTerm (u θ : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * u ^ (k + 1) * Real.sin ((k + 1 : ℕ) * θ) / ((k + 1 : ℕ) : ℝ) ^ 2

/-- Squared geometric circle distance in cosine coordinates. -/
theorem norm_circleLogSection_sq (d a t : ℝ) :
    ‖(d : ℂ) + (a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 =
      d ^ 2 + a ^ 2 + 2 * d * a * Real.cos t := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_add]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq t

/-- The clipped upper-semicircle potential has the exact intersecting-circle series of
`DOZZ.circleLogPotential`. -/
theorem clipped_circleLog_integral_intersection {d a b : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hb : 0 < b) (hupper : b < d + a) (hlower : |d - a| < b) :
    (1 / Real.pi) * (∫ t in 0..Real.pi,
      Real.log (max b ‖(d : ℂ) + (a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖)) =
      let θ := Real.arccos ((b ^ 2 - d ^ 2 - a ^ 2) / (2 * d * a))
      let c := max d a
      let u := min d a / c
      Real.log b + θ / Real.pi * Real.log (c / b) +
        (1 / Real.pi) * (∑' k, circleLogSeriesTerm u θ k) := by
  have harg : (b ^ 2 - d ^ 2 - a ^ 2) / (2 * d * a) ∈ Ioo (-1 : ℝ) 1 := by
    have hden : 0 < 2 * d * a := by positivity
    refine ⟨(lt_div_iff₀ hden).mpr ?_, (div_lt_iff₀ hden).mpr ?_⟩
    · have hs : (d - a) ^ 2 < b ^ 2 := by simpa only [sq_abs, ← sq] using mul_self_lt_mul_self (abs_nonneg (d - a)) hlower
      linarith
    · linarith [mul_self_lt_mul_self hb.le hupper]
  let θ := Real.arccos ((b ^ 2 - d ^ 2 - a ^ 2) / (2 * d * a))
  have hθ : θ ∈ Ioo (0 : ℝ) Real.pi := ⟨Real.arccos_pos.mpr harg.2, Real.arccos_lt_pi.mpr harg.1⟩
  have hcut : ‖(d : ℂ) + (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = b := by
    have hn := norm_circleLogSection_sq d a θ
    rw [Real.cos_arccos harg.1.le harg.2.le, mul_div_cancel₀ _ (by positivity : 2 * d * a ≠ 0)] at hn
    exact (pow_left_inj₀ (norm_nonneg _) hb.le two_ne_zero).1 (by rw [hn]; ring)
  have hmono : AntitoneOn (fun t : ℝ => ‖(d : ℂ) + (a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖) (Icc (0 : ℝ) Real.pi) :=
    fun t ht s hs hts => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      linarith [norm_circleLogSection_sq d a t, norm_circleLogSection_sq d a s,
        mul_le_mul_of_nonneg_left (Real.antitoneOn_cos ht hs hts) (by positivity : 0 ≤ 2 * d * a)]
  have hne {u t : ℝ} (hu : u ∈ Icc 0 1) (ht : t ∈ Ico 0 Real.pi) : 1 + (u : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := by
    have hc : -1 < Real.cos t := by simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi ht.1 le_rfl ht.2
    have hp : 0 < 1 + u * Real.cos t := by
      by_cases hcos : 0 ≤ Real.cos t
      · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu.1 hcos)
      · have hm := mul_le_mul_of_nonpos_right hu.2 (le_of_not_ge hcos); linarith
    intro h; have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.zero_re] at hr
    linarith
  have htsum {u : ℝ} (hu : u ∈ Icc 0 1) :
      (∫ t in 0..θ, Real.log ‖1 + (u : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖) = ∑' k, circleLogSeriesTerm u θ k := by
    have hcontS : Continuous (fun v : Icc (0 : ℝ) 1 => ∑' k, circleLogSeriesTerm v.val θ k) := by
      refine continuous_tsum (fun _ => by unfold circleLogSeriesTerm; fun_prop)
        ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num)))
        fun k v => ?_
      have hp : |v.1| ^ (k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) (by rw [abs_of_nonneg v.2.1]; exact v.2.2)
      simp only [circleLogSeriesTerm, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
      exact div_le_div_of_nonneg_right ((mul_le_mul hp (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)) (sq_nonneg _)
    have hcontA : Continuous (fun v : Icc (0 : ℝ) 1 => ∫ t in 0..θ, Real.log ‖1 + (v.val : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖) := by
      let clip : ℝ → ℝ := fun t => max 0 (min θ t)
      have hc : Continuous (fun p : Icc (0 : ℝ) 1 × ℝ => Real.log ‖1 + (p.1.val : ℂ) * Complex.exp ((clip p.2 : ℂ) * Complex.I)‖) :=
        Continuous.log (by unfold clip; fun_prop) fun p =>
          norm_ne_zero_iff.mpr (hne p.1.2 ⟨le_max_left _ _, (max_le hθ.1.le (min_le_left _ _)).trans_lt hθ.2⟩)
      refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun v : Icc (0 : ℝ) 1 => fun t : ℝ => Real.log ‖1 + (v.val : ℂ) * Complex.exp ((clip t : ℂ) * Complex.I)‖) hc 0 θ).congr fun v =>
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le hθ.1.le] at ht; dsimp only [clip]; rw [min_eq_right ht.2, max_eq_right ht.1]
    have heq : EqOn (fun v : Icc (0 : ℝ) 1 => ∫ t in 0..θ, Real.log ‖1 + (v.val : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖)
        (fun v : Icc (0 : ℝ) 1 => ∑' k, circleLogSeriesTerm v.val θ k) {v : Icc (0 : ℝ) 1 | v.val < 1} := by
      intro v hv
      have hv1 : v.1 < 1 := hv
      let cosTerm : ℕ → ℝ → ℝ := fun k t => (-1 : ℝ) ^ k * v.1 ^ (k + 1) * Real.cos ((k + 1 : ℕ) * t) / ((k + 1 : ℕ) : ℝ)
      have hterm k : (∫ t in 0..θ, cosTerm k t) = circleLogSeriesTerm v.1 θ k := by
        rw [show cosTerm k = fun t => ((-1 : ℝ) ^ k * v.1 ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * t) by
            funext t; dsimp [cosTerm]; ring,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0), integral_cos]
        simp only [mul_zero, Real.sin_zero, sub_zero, circleLogSeriesTerm]; ring
      have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (F := cosTerm)
        (fun k (_ : ℝ) => v.1 ^ k) (fun k => (by dsimp [cosTerm]; fun_prop : Continuous (cosTerm k)).aestronglyMeasurable)
        (fun k => Eventually.of_forall fun t _ => by
          have hp : 0 ≤ v.1 ^ (k + 1) := pow_nonneg v.2.1 _
          simp only [cosTerm, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg v.2.1, abs_of_nonneg (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
          exact ((div_le_div_of_nonneg_right (mul_le_of_le_one_right hp (Real.abs_cos_le_one _)) (by positivity)).trans
            (div_le_self hp (by norm_cast; omega))).trans (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg v.2.1 _) v.2.2))
        (Eventually.of_forall fun _ _ => summable_geometric_of_lt_one v.2.1 hv1)
        (intervalIntegrable_const (a := 0) (b := θ))
        (Eventually.of_forall fun t _ => by
          let z : ℂ := (v.1 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
          have hz : ‖z‖ < 1 := by simpa only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg v.2.1,
            Complex.norm_exp_ofReal_mul_I, mul_one] using hv1
          have hshift := (hasSum_nat_add_iff 1 (f := fun n : ℕ => (-1 : ℂ) ^ (n + 1) * z ^ n / (n : ℂ))).mpr
            (by simpa only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, add_zero] using Complex.hasSum_taylorSeries_log hz)
          have h := Complex.hasSum_re hshift; rw [Complex.log_re] at h
          refine h.congr_fun fun k => ?_
          have hexp : Complex.exp ((t : ℂ) * Complex.I) ^ (k + 1) = Complex.exp ((((k + 1 : ℕ) : ℝ) * t : ℝ) * Complex.I) := by
            rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
          have hsign : (-1 : ℂ) ^ (k + 1 + 1) = ((-1 : ℝ) ^ k : ℂ) := by simp only [pow_add, pow_one, Complex.ofReal_neg, Complex.ofReal_one]; ring
          dsimp only [z, cosTerm]; rw [hsign, mul_pow, hexp]; simp only [← Complex.ofReal_pow]; rw [← mul_assoc, ← Complex.ofReal_mul]
          rw [← Complex.ofReal_natCast (k + 1), Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re])
      simpa only [hterm] using hdom.tsum_eq.symm
    exact heq.closure hcontA hcontS (x := ⟨u, hu⟩) (by
      rw [closure_subtype, show Subtype.val '' {v : Icc (0 : ℝ) 1 | v.val < 1} = Ico (0 : ℝ) 1 from by
        ext v; exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨w.2.1, hw⟩, fun hv => ⟨⟨v, hv.1, hv.2.le⟩, hv.2, rfl⟩⟩,
        closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
      exact hu)
  let c := max d a; let u := min d a / c
  have hc : 0 < c := hd.trans_le (le_max_left _ _)
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (le_min hd.le ha.le) hc.le, (div_le_one hc).mpr ((min_le_left _ _).trans (le_max_left _ _))⟩
  have hfac (t : ℝ) : ‖(d : ℂ) + (a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ =
      c * ‖1 + (u : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := by
    have h1 (p q : ℝ) (hp : 0 < p) : ‖(p : ℂ) + (q : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ =
        p * ‖1 + ((q / p : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := by
      rw [show (p : ℂ) + (q : ℂ) * Complex.exp ((t : ℂ) * Complex.I) =
          (p : ℂ) * (1 + ((q / p : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) by
            push_cast; field_simp [Complex.ofReal_ne_zero.mpr hp.ne'],
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    rcases le_total a d with h | h
    · dsimp only [c, u]; rw [max_eq_left h, min_eq_right h]; exact h1 d a hd
    · dsimp only [c, u]; rw [max_eq_right h, min_eq_left h]
      have hsw : ‖(d : ℂ) + (a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ =
          ‖(a : ℂ) + (d : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ :=
        (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
          (by rw [norm_circleLogSection_sq d a t, norm_circleLogSection_sq a d t]; ring)
      rw [hsw]; exact h1 a d ha
  let f : ℝ → ℝ := fun t => Real.log (max b ‖(d : ℂ) + (a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖)
  have hf : Continuous f := Continuous.log (by fun_prop) fun _ => (hb.trans_le (le_max_left _ _)).ne'
  have hleft : (∫ t in 0..θ, f t) = θ * Real.log c + ∑' k, circleLogSeriesTerm u θ k := by
    have hcongr : (∫ t in 0..θ, f t) = ∫ t in 0..θ, (Real.log c + Real.log ‖1 + (u : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hθ.1.le] at ht
        have hb' := hmono ⟨ht.1, ht.2.trans hθ.2.le⟩ ⟨hθ.1.le, hθ.2.le⟩ ht.2
        dsimp only [f] at hb' ⊢; rw [hcut] at hb'; rw [max_eq_right hb', hfac t,
          Real.log_mul hc.ne' (norm_ne_zero_iff.mpr (hne hu ⟨ht.1, ht.2.trans_lt hθ.2⟩))]
    have hint2 : IntervalIntegrable (fun t : ℝ => Real.log ‖1 + (u : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖) volume 0 θ :=
      (ContinuousOn.log (by fun_prop) fun t ht => by
        rw [uIcc_of_le hθ.1.le] at ht; exact norm_ne_zero_iff.mpr (hne hu ⟨ht.1, ht.2.trans_lt hθ.2⟩)).intervalIntegrable
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint2,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, htsum hu]
  have hright : (∫ t in θ..Real.pi, f t) = (Real.pi - θ) * Real.log b := by
    have hcongr : (∫ t in θ..Real.pi, f t) = ∫ _t in θ..Real.pi, Real.log b :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hθ.2.le] at ht
        have hb' := hmono ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans ht.1, ht.2⟩ ht.1
        dsimp only [f] at hb' ⊢; rw [hcut] at hb'; rw [max_eq_left hb']
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  change (1 / Real.pi) * (∫ t in 0..Real.pi, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 θ) (hf.intervalIntegrable θ Real.pi),
    hleft, hright]
  change (1 / Real.pi) * (θ * Real.log c + (∑' k, circleLogSeriesTerm u θ k) + (Real.pi - θ) * Real.log b) =
    Real.log b + θ / Real.pi * Real.log (c / b) + (1 / Real.pi) * (∑' k, circleLogSeriesTerm u θ k)
  rw [Real.log_div hc.ne' hb.ne']; field_simp [Real.pi_ne_zero]; ring

end DOZZ.Proofs
