module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import PottsDiscontinuity.Bethe.RatioProducts

@[expose] public section

open Set Filter Finset Complex Asymptotics
open scoped Topology BigOperators

namespace PottsDiscontinuity.Bethe

open BetheAnsatz

noncomputable def ratioEll (c x : ℝ) : ℝ := Real.log ‖M c (z x)‖
noncomputable def ratioNumerator (c x : ℝ) : ℝ := (c ^ 2 - 2) ^ 2 + 2 * (c ^ 2 - 1) * (1 + Real.cos x)
noncomputable def ratioEllPrime (c x : ℝ) : ℝ := -(c ^ 2 - 1) * Real.sin x / ratioNumerator c x - Real.sin x / (2 * (1 - Real.cos x))
noncomputable def ratioEllSecond (c x : ℝ) : ℝ :=
  1 / (2 * (1 - Real.cos x)) - (c ^ 2 - 1) * Real.cos x / ratioNumerator c x -
    2 * (c ^ 2 - 1) ^ 2 * Real.sin x ^ 2 / ratioNumerator c x ^ 2
noncomputable def ratioRegularPart (c x : ℝ) : ℝ := ‖1 - (c : ℂ) ^ 2 - z x‖ / |Real.sinc (x / 2)|
noncomputable def ratioWallisFactor (k : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2

lemma ratio_ell_neg (c x : ℝ) : ratioEll c (-x) = ratioEll c x := by
  unfold ratioEll; rw [ratio_M_neg, Complex.norm_conj]

lemma ratio_ell_zero (c : ℝ) : ratioEll c 0 = 0 := by simp [ratioEll, M]

lemma ratio_exp_ell {c : ℝ} (hc : 2 < c) (x : ℝ) : Real.exp (ratioEll c x) = ‖M c (z x)‖ :=
  Real.exp_log (norm_pos_iff.mpr (ratio_M_ne_zero hc x))

lemma ratio_exp_sum_ell {ι : Type*} [Fintype ι] {c : ℝ} (hc : 2 < c) (u : ι → ℝ) :
    Real.exp (∑ j, ratioEll c (u j)) = ∏ j, ‖M c (z (u j))‖ := by
  rw [Real.exp_sum]; exact prod_congr rfl fun _ _ => ratio_exp_ell hc _

lemma ratio_numerator_pos {c : ℝ} (hc : 2 < c) (x : ℝ) : 0 < ratioNumerator c x := by
  have hc2 : 4 < c ^ 2 := by nlinarith
  have := mul_nonneg (show 0 ≤ 2 * (c ^ 2 - 1) by linarith) (show 0 ≤ 1 + Real.cos x by linarith [Real.neg_one_le_cos x])
  unfold ratioNumerator; nlinarith [sq_pos_of_pos (show 0 < c ^ 2 - 2 by linarith)]

lemma ratio_one_sub_cos_lower {x : ℝ} (hx : x ∈ Icc (-Real.pi) Real.pi) :
    2 * x ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos x := by
  have hxhalf : |x / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_two]; linarith [abs_le.2 ⟨by linarith [hx.1], hx.2⟩]
  have hsq := (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 (Real.mul_abs_le_abs_sin hxhalf)
  rw [abs_div, abs_two, mul_pow, div_pow, div_pow, sq_abs, sq_abs, Real.sin_sq_eq_half_sub, show 2 * (x / 2) = x by ring] at hsq
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  rw [div_le_iff₀ hpi]; field_simp at hsq; nlinarith only [hsq]

lemma ratio_one_sub_cos_pos {x : ℝ} (hx : x ∈ Icc (-Real.pi) Real.pi) (hx0 : x ≠ 0) : 0 < 1 - Real.cos x :=
  lt_of_lt_of_le (by positivity) (ratio_one_sub_cos_lower hx)

lemma ratio_ell_eq_logs {c x : ℝ} (hc : 2 < c) (hx : x ∈ Ioo (-Real.pi) Real.pi) (hx0 : x ≠ 0) :
    ratioEll c x = (1 / 2 : ℝ) * Real.log (ratioNumerator c x) - (1 / 2 : ℝ) * Real.log (2 * (1 - Real.cos x)) := by
  have hn := ratio_numerator_pos hc x
  have hd := ratio_one_sub_cos_pos (Ioo_subset_Icc_self hx) hx0
  have hden : 1 - z x ≠ 0 := sub_ne_zero.2 (Ne.symm (z_ne_one hx hx0))
  have hsq : Complex.normSq (M c (z x)) = ratioNumerator c x / (2 * (1 - Real.cos x)) := by
    have hM : M c (z x) = (1 - (c : ℂ) ^ 2 - z x) / (1 - z x) := by unfold M; field_simp; ring
    rw [hM, Complex.normSq_div]; unfold z; rw [exp_I_mul_ofReal]
    have hsin := Real.sin_sq_add_cos_sq x
    simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
      one_re, one_im, ofReal_re, ofReal_im, pow_two, I_re, I_im, mul_zero, zero_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
    unfold ratioNumerator; congr 1 <;> nlinarith only [hsin]
  rw [Complex.normSq_eq_norm_sq] at hsq
  have hl := congrArg Real.log hsq
  rw [Real.log_pow, Real.log_div hn.ne' (mul_pos two_pos hd).ne'] at hl
  unfold ratioEll; norm_num at hl; linarith only [hl]

lemma ratio_hasDerivAt_numerator (c x : ℝ) : HasDerivAt (ratioNumerator c) (-2 * (c ^ 2 - 1) * Real.sin x) x := by
  convert (((Real.hasDerivAt_cos x).const_add 1).const_mul (2 * (c ^ 2 - 1))).const_add ((c ^ 2 - 2) ^ 2) using 1
  · funext y; unfold ratioNumerator; ring
  · ring

lemma ratio_hasDerivAt_ell {c x : ℝ} (hc : 2 < c) (hx : x ∈ Ioo (-Real.pi) Real.pi) (hx0 : x ≠ 0) :
    HasDerivAt (ratioEll c) (ratioEllPrime c x) x := by
  have hn := ratio_numerator_pos hc x
  have hd := ratio_one_sub_cos_pos (Ioo_subset_Icc_self hx) hx0
  have hden : HasDerivAt (fun y => 2 * (1 - Real.cos y)) (2 * Real.sin x) x := by
    convert ((Real.hasDerivAt_cos x).const_sub 1).const_mul 2 using 1; ring
  have h := (((ratio_hasDerivAt_numerator c x).log hn.ne').const_mul (1 / 2 : ℝ)).sub
    ((hden.log (mul_pos two_pos hd).ne').const_mul (1 / 2 : ℝ))
  refine (h.congr_deriv (by unfold ratioEllPrime; ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2, eventually_ne_nhds hx0] with y hy hy0
  exact ratio_ell_eq_logs hc hy hy0

lemma ratio_ellPrime_weighted_bound {c : ℝ} (hc : 2 < c) {x : ℝ} (hx : x ∈ Icc (-Real.pi) Real.pi) :
    |x * ratioEllPrime c x| ≤ Real.pi * (c ^ 2 - 1) / (c ^ 2 - 2) ^ 2 + Real.pi ^ 2 / 4 := by
  have hc2 : 4 < c ^ 2 := by nlinarith
  have hc1 : 0 < c ^ 2 - 1 := by linarith
  have ha0 : 0 < (c ^ 2 - 2) ^ 2 := sq_pos_of_pos (by linarith)
  have ha := ratio_numerator_pos hc x
  have halower : (c ^ 2 - 2) ^ 2 ≤ ratioNumerator c x := by
    unfold ratioNumerator; nlinarith [Real.neg_one_le_cos x]
  by_cases hx0 : x = 0
  · subst x; simp only [zero_mul, abs_zero]; positivity
  have hd := ratio_one_sub_cos_pos hx hx0
  have hfirstx : |x * (-(c ^ 2 - 1) * Real.sin x / ratioNumerator c x)| ≤ Real.pi * (c ^ 2 - 1) / (c ^ 2 - 2) ^ 2 := by
    rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos ha, abs_of_pos (by linarith : 0 < c ^ 2 - 1)]
    have h1 : (c ^ 2 - 1) * |Real.sin x| / ratioNumerator c x ≤ (c ^ 2 - 1) / (c ^ 2 - 2) ^ 2 :=
      (div_le_div_of_nonneg_right (by nlinarith [Real.abs_sin_le_one x]) ha.le).trans
        (div_le_div_of_nonneg_left (by linarith) ha0 halower)
    exact (mul_le_mul (abs_le.2 ⟨by linarith [hx.1], hx.2⟩) h1 (by positivity) Real.pi_pos.le).trans_eq (by ring)
  have hsecondx : |x * (Real.sin x / (2 * (1 - Real.cos x)))| ≤ Real.pi ^ 2 / 4 := by
    rw [← mul_div_assoc, abs_div, abs_mul, abs_of_pos (mul_pos two_pos hd), div_le_iff₀ (mul_pos two_pos hd)]
    have hsin : |x| * |Real.sin x| ≤ x ^ 2 := by
      simpa only [← pow_two, sq_abs] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := x)) (abs_nonneg x)
    have hcos := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).1 (ratio_one_sub_cos_lower hx)
    nlinarith only [hsin, hcos]
  unfold ratioEllPrime; rw [mul_sub]; exact (abs_sub _ _).trans (add_le_add hfirstx hsecondx)

lemma ratio_scaled_root_log_bound {c x y C : ℝ} {N : ℕ} (hc : 2 < c) (hN : 0 < N) (hC : 0 ≤ C)
    (hlarge : 2 * C ≤ N) (hx : x ∈ Ioo (-Real.pi) Real.pi) (hy : y ∈ Ioo (-Real.pi) Real.pi)
    (hshift : |(N : ℝ) * (x - y)| ≤ C * |x|) :
    |(N : ℝ) * (ratioEll c x - ratioEll c y)| ≤ 2 * (Real.pi * (c ^ 2 - 1) / (c ^ 2 - 2) ^ 2 + Real.pi ^ 2 / 4) * C := by
  have hc2 : 4 < c ^ 2 := by nlinarith
  let B := Real.pi * (c ^ 2 - 1) / (c ^ 2 - 2) ^ 2 + Real.pi ^ 2 / 4
  have hB : 0 ≤ B := add_nonneg (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (sq_nonneg _)) (by positivity)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.2 hN
  by_cases hx0 : x = 0
  · have hy0 : y = 0 := abs_eq_zero.1 (by
      have h1 : (N : ℝ) * |y| ≤ 0 := by simpa [hx0, abs_mul, abs_of_pos hNp] using hshift
      nlinarith [abs_nonneg y])
    rw [hx0, hy0, sub_self, mul_zero, abs_zero]; positivity
  have hsmall : |y - x| ≤ C * |x| / N := by
    rw [le_div_iff₀ hNp]; rw [abs_mul, abs_of_pos hNp, abs_sub_comm x y] at hshift; linarith
  have hclose : |y - x| ≤ |x| / 2 := hsmall.trans ((div_le_iff₀ hNp).2 (by nlinarith [mul_le_mul_of_nonneg_right hlarge (abs_nonneg x)]))
  have hseg : uIcc x y ⊆ Ioo (-Real.pi) Real.pi := fun t ht => by
    rcases le_total x y with h | h <;> [rw [uIcc_of_le h] at ht; rw [uIcc_of_ge h] at ht] <;> exact ⟨by linarith [hx.1, hy.1, ht.1], by linarith [hx.2, hy.2, ht.2]⟩
  have haway : ∀ t ∈ uIcc x y, |x| / 2 ≤ |t| ∧ t ≠ 0 := fun t ht => by
    have htx : |t - x| ≤ |y - x| := by
      rcases le_total x y with h | h
      · rw [uIcc_of_le h] at ht; rw [abs_of_nonneg (sub_nonneg.2 ht.1), abs_of_nonneg (sub_nonneg.2 h)]; linarith [ht.2]
      · rw [uIcc_of_ge h] at ht; rw [abs_of_nonpos (sub_nonpos.2 ht.2), abs_of_nonpos (sub_nonpos.2 h)]; linarith [ht.1]
    have htri : |x| ≤ |t| + |t - x| := by have := abs_add_le t (x - t); rwa [add_sub_cancel, abs_sub_comm x t] at this
    have hxpos := abs_pos.2 hx0
    exact ⟨by linarith, fun hz => by rw [hz, zero_sub, abs_neg] at htx; linarith⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ratioEll c) (C := 2 * B / |x|)
    (fun t ht => (ratio_hasDerivAt_ell hc (hseg ht) (haway t ht).2).hasDerivWithinAt)
    (fun t ht => by
      have hb : |t| * |ratioEllPrime c t| ≤ B := by
        simpa only [abs_mul] using ratio_ellPrime_weighted_bound hc (Ioo_subset_Icc_self (hseg ht))
      rw [Real.norm_eq_abs, le_div_iff₀ (abs_pos.2 hx0)]
      nlinarith [mul_le_mul_of_nonneg_right (haway t ht).1 (abs_nonneg (ratioEllPrime c t))])
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hb : |ratioEll c y - ratioEll c x| ≤ (2 * B * C) / N :=
    hmv.trans ((mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq (by field_simp [(abs_pos.2 hx0).ne']))
  rw [abs_mul, abs_of_pos hNp, abs_sub_comm (ratioEll c x), mul_comm]
  exact (le_div_iff₀ hNp).1 hb

lemma ratio_scaled_ell_tendsto {ι : Type*} {l : Filter ι} {c x d : ℝ} (hc : 2 < c)
    (hx : x ∈ Ioo (-Real.pi) Real.pi) (hx0 : x ≠ 0) (u v a : ι → ℝ)
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 x)) (hd : Tendsto (fun i => a i * (u i - v i)) l (𝓝 d)) :
    Tendsto (fun i => a i * (ratioEll c (u i) - ratioEll c (v i))) l (𝓝 (ratioEllPrime c x * d)) := by
  have hcont : ContinuousAt (ratioEllPrime c) x := by
    have hn : (c ^ 2 - 2) ^ 2 + 2 * (c ^ 2 - 1) * (1 + Real.cos x) ≠ 0 := (ratio_numerator_pos hc x).ne'
    have hd' : 2 * (1 - Real.cos x) ≠ 0 := mul_ne_zero two_ne_zero (ratio_one_sub_cos_pos (Ioo_subset_Icc_self hx) hx0).ne'
    unfold ratioEllPrime ratioNumerator; fun_prop (disch := assumption)
  have hf : HasStrictDerivAt (ratioEll c) (ratioEllPrime c x) x :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (by filter_upwards [Ioo_mem_nhds hx.1 hx.2, eventually_ne_nhds hx0] with y hy hy0; exact ratio_hasDerivAt_ell hc hy hy0) hcont
  have hrem : (fun i => ratioEll c (u i) - ratioEll c (v i) - (u i - v i) * ratioEllPrime c x) =o[l] (fun i => u i - v i) := by
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      (hasStrictDerivAt_iff_hasStrictFDerivAt.1 hf).isLittleO.comp_tendsto (hu.prodMk_nhds hv)
  have hz : Tendsto (fun i => a i * (ratioEll c (u i) - ratioEll c (v i) - (u i - v i) * ratioEllPrime c x)) l (𝓝 0) :=
    ((isBigO_refl a l).smul_isLittleO hrem).tendsto_zero_of_tendsto (by simpa only [Pi.smul_apply, smul_eq_mul] using hd)
  simpa only [zero_add] using (hz.add (hd.const_mul (ratioEllPrime c x))).congr fun i => by ring

lemma ratio_midpoint_log_bound {c : ℝ} (hc : 2 < c) :
    ∃ B ≥ 0, ∀ a b : ℝ, 0 < a → a ≤ b → b < Real.pi →
      |2 * ratioEll c ((a + b) / 2) - ratioEll c a - ratioEll c b| ≤ B * ((b - a) / a) ^ 2 := by
  let R : ℝ → ℝ := fun x => -(c ^ 2 - 1) * Real.cos x / ratioNumerator c x - 2 * (c ^ 2 - 1) ^ 2 * Real.sin x ^ 2 / ratioNumerator c x ^ 2
  have hA : Continuous (ratioNumerator c) := by unfold ratioNumerator; fun_prop
  have hR : Continuous R := ((continuous_const.mul Real.continuous_cos).div hA fun x => (ratio_numerator_pos hc x).ne').sub
    ((continuous_const.mul (Real.continuous_sin.pow 2)).div (hA.pow 2) fun x => pow_ne_zero 2 (ratio_numerator_pos hc x).ne')
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc : IsCompact (Icc (-Real.pi) Real.pi)).exists_bound_of_continuousOn hR.continuousOn
  let B := Real.pi ^ 2 / 4 + Real.pi ^ 2 * max B₀ 0
  refine ⟨B, by positivity, fun a b ha hab hb => ?_⟩
  have hInt : ∀ x ∈ Icc a b, x ∈ Ioo (-Real.pi) Real.pi := fun x hx => ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  have hder2 : ∀ x ∈ Icc a b, HasDerivAt (ratioEllPrime c) (ratioEllSecond c x) x := fun x hx => by
    have hx' := Ioo_subset_Icc_self (hInt x hx); have hx0 := (ha.trans_le hx.1).ne'
    have hn := ratio_numerator_pos hc x; have hd := ratio_one_sub_cos_pos hx' hx0
    have hden : HasDerivAt (fun y => 2 * (1 - Real.cos y)) (2 * Real.sin x) x := by convert ((Real.hasDerivAt_cos x).const_sub 1).const_mul 2 using 1; ring
    have h := (((Real.hasDerivAt_sin x).const_mul (-(c ^ 2 - 1))).div (ratio_hasDerivAt_numerator c x) hn.ne').sub
      ((Real.hasDerivAt_sin x).div hden (mul_pos two_pos hd).ne')
    refine h.congr_deriv ?_
    have h1 : (-(c ^ 2 - 1) * Real.cos x * ratioNumerator c x - -(c ^ 2 - 1) * Real.sin x * (-2 * (c ^ 2 - 1) * Real.sin x)) / ratioNumerator c x ^ 2 =
        -(c ^ 2 - 1) * Real.cos x / ratioNumerator c x - 2 * (c ^ 2 - 1) ^ 2 * Real.sin x ^ 2 / ratioNumerator c x ^ 2 := by field_simp
    have h2 : (Real.cos x * (2 * (1 - Real.cos x)) - Real.sin x * (2 * Real.sin x)) / (2 * (1 - Real.cos x)) ^ 2 = -1 / (2 * (1 - Real.cos x)) := by
      field_simp; nlinarith only [Real.sin_sq_add_cos_sq x]
    change _ - _ = ratioEllSecond c x; rw [h1, h2]; unfold ratioEllSecond; ring
  have hbnd2 : ∀ x ∈ Icc a b, |ratioEllSecond c x| ≤ B / a ^ 2 := fun x hx => by
    have hx' := Ioo_subset_Icc_self (hInt x hx); have hxp := ha.trans_le hx.1
    have hd := ratio_one_sub_cos_pos hx' hxp.ne'
    have hx2 : x ^ 2 ≤ Real.pi ^ 2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) Real.pi_pos.le).2 (abs_le.2 ⟨by linarith [hx'.1], hx'.2⟩)
    have hsing : |x ^ 2 * (1 / (2 * (1 - Real.cos x)))| ≤ Real.pi ^ 2 / 4 := by
      rw [mul_one_div, abs_div, abs_of_nonneg (sq_nonneg x), abs_of_pos (mul_pos two_pos hd), div_le_iff₀ (mul_pos two_pos hd)]
      nlinarith only [(div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).1 (ratio_one_sub_cos_lower hx')]
    have hreg : |x ^ 2 * R x| ≤ Real.pi ^ 2 * max B₀ 0 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      exact mul_le_mul hx2 ((show |R x| ≤ B₀ by simpa only [Real.norm_eq_abs] using hB₀ x hx').trans (le_max_left _ _)) (abs_nonneg _) (sq_nonneg _)
    have hxw : x ^ 2 * |ratioEllSecond c x| ≤ B := by
      rw [← abs_of_nonneg (sq_nonneg x), ← abs_mul, show ratioEllSecond c x = 1 / (2 * (1 - Real.cos x)) + R x by unfold ratioEllSecond R; ring, mul_add]
      exact (abs_add_le _ _).trans (add_le_add hsing hreg)
    rw [le_div_iff₀ (sq_pos_of_pos ha)]
    nlinarith [mul_le_mul_of_nonneg_right ((sq_le_sq₀ ha.le hxp.le).2 hx.1) (abs_nonneg (ratioEllSecond c x))]
  let m := (a + b) / 2
  have hm : m ∈ Icc a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let g : ℝ → ℝ := ratioEll c - fun x => ratioEllPrime c m * x
  have hgLip : ∀ x ∈ Icc a b, |g x - g m| ≤ B / a ^ 2 * (b - a) * |x - m| := fun x hx => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (C := B / a ^ 2 * (b - a))
      (fun y hy => by
        simpa only [mul_one] using
          ((ratio_hasDerivAt_ell hc (hInt y hy) (ha.trans_le hy.1).ne').sub ((hasDerivAt_id' y).const_mul (ratioEllPrime c m))).hasDerivWithinAt)
      (fun y hy => by
        have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ratioEllPrime c) (C := B / a ^ 2)
          (fun t ht => (hder2 t ht).hasDerivWithinAt) (fun t ht => by simpa only [Real.norm_eq_abs] using hbnd2 t ht) (convex_Icc a b) hm hy
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
        rw [Real.norm_eq_abs]
        exact hlip.trans (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hy.1, hm.2], by linarith [hy.2, hm.1]⟩) (by positivity)))
      (convex_Icc a b) hm hx
    simpa only [Real.norm_eq_abs] using this
  have hga := hgLip a ⟨le_rfl, hab⟩; have hgb := hgLip b ⟨hab, le_rfl⟩
  rw [abs_of_nonpos (sub_nonpos.2 hm.1), show -(a - m) = (b - a) / 2 by dsimp [m]; ring] at hga
  rw [abs_of_nonneg (sub_nonneg.2 hm.2), show b - m = (b - a) / 2 by dsimp [m]; ring] at hgb
  have htri := abs_sub (-(g a - g m)) (g b - g m); rw [abs_neg] at htri
  change |2 * ratioEll c m - ratioEll c a - ratioEll c b| ≤ _
  rw [show 2 * ratioEll c m - ratioEll c a - ratioEll c b = -(g a - g m) - (g b - g m) by dsimp [g, m]; ring]
  have he : B / a ^ 2 * (b - a) ^ 2 = B * ((b - a) / a) ^ 2 := by ring
  nlinarith only [hga, hgb, htri, he]

lemma ratio_regularPart_eq_mul_norm {c x : ℝ} (hx : x ∈ Ioo (-Real.pi) Real.pi) (hx0 : x ≠ 0) :
    ratioRegularPart c x = |x| * ‖M c (z x)‖ := by
  have hden : 1 - z x ≠ 0 := sub_ne_zero.2 (Ne.symm (z_ne_one hx hx0))
  have hM : M c (z x) = (1 - (c : ℂ) ^ 2 - z x) / (1 - z x) := by unfold M; field_simp; ring
  have hnd : ‖1 - z x‖ = |x| * |Real.sinc (x / 2)| := by
    unfold z; rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
      Real.sinc_of_ne_zero (div_ne_zero hx0 two_ne_zero), abs_div, abs_div, abs_two]; field_simp
  have hsinc : |Real.sinc (x / 2)| ≠ 0 := (mul_ne_zero_iff.1 (by rwa [← hnd, norm_ne_zero_iff])).2
  rw [hM, norm_div, hnd]; unfold ratioRegularPart; field_simp [(abs_pos.2 hx0).ne']

lemma ratio_regularPart_tendsto {ι : Type*} {l : Filter ι} (c : ℝ) {x : ι → ℝ} (hxlim : Tendsto x l (𝓝 0)) :
    Tendsto (fun i => ratioRegularPart c (x i)) l (𝓝 (c ^ 2)) := by
  have h0 : ratioRegularPart c 0 = c ^ 2 := by
    unfold ratioRegularPart; rw [z_zero, show (1 : ℂ) - (c : ℂ) ^ 2 - 1 = -((c : ℂ) ^ 2) by ring,
      norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; simp
  have hc : ContinuousAt (ratioRegularPart c) 0 := by unfold ratioRegularPart z; fun_prop (disch := simp)
  simpa only [h0, Function.comp_def] using hc.tendsto.comp hxlim

lemma ratio_scaled_inverse_norm_tendsto {ι : Type*} {l : Filter ι} {c a : ℝ} (hc : 2 < c)
    (N x : ι → ℝ) (hx : ∀ i, x i ∈ Ioo (-Real.pi) Real.pi) (hxpos : ∀ i, 0 < x i)
    (hxlim : Tendsto x l (𝓝 0)) (hscale : Tendsto (fun i => N i * x i) l (𝓝 a)) :
    Tendsto (fun i => N i * ‖M c (z (x i))‖⁻¹) l (𝓝 (a / c ^ 2)) :=
  (hscale.div (ratio_regularPart_tendsto c hxlim) (pow_ne_zero 2 (by linarith))).congr fun i => by
    dsimp; rw [ratio_regularPart_eq_mul_norm (hx i) (hxpos i).ne', abs_of_pos (hxpos i)]
    field_simp [(hxpos i).ne', norm_ne_zero_iff.2 (ratio_M_ne_zero hc (x i))]

lemma ratio_half_integer_midpoint_log_tendsto {ι : Type*} {l : Filter ι} {c ρ : ℝ} (hc : 2 < c)
    (hρ : 0 < ρ) (k : ℕ) (N : ι → ℝ) (hN : ∀ i, N i ≠ 0) (hNlim : Tendsto N l atTop)
    (x y : ι → ℝ) (hx : ∀ i, x i ∈ Ioo (-Real.pi) Real.pi) (hy : ∀ i, y i ∈ Ioo (-Real.pi) Real.pi)
    (hxpos : ∀ i, 0 < x i) (hypos : ∀ i, 0 < y i)
    (hscaleX : Tendsto (fun i => N i * x i) l (𝓝 (((k : ℝ) + 1 / 2) / ρ)))
    (hscaleY : Tendsto (fun i => N i * y i) l (𝓝 (((k : ℝ) + 3 / 2) / ρ))) :
    Tendsto (fun i => 2 * ratioEll c ((x i + y i) / 2) - ratioEll c (x i) - ratioEll c (y i)) l
      (𝓝 (Real.log (ratioWallisFactor k))) := by
  have hnormDiv : ∀ (u : ι → ℝ) (a : ℝ), 0 < a → (∀ i, u i ∈ Ioo (-Real.pi) Real.pi) → (∀ i, 0 < u i) →
      Tendsto (fun i => N i * u i) l (𝓝 a) → Tendsto (fun i => ‖M c (z (u i))‖ / N i) l (𝓝 (c ^ 2 / a)) :=
    fun u a ha hu hup hs => by
      have hulim : Tendsto u l (𝓝 0) := (hs.div_atTop hNlim).congr fun i => by field_simp [hN i]
      exact ((ratio_regularPart_tendsto c hulim).div hs ha.ne').congr fun i => by
        dsimp; rw [ratio_regularPart_eq_mul_norm (hu i) (hup i).ne', abs_of_pos (hup i)]; field_simp [(hup i).ne', hN i]
  let a := ((k : ℝ) + 1 / 2) / ρ; let b := ((k : ℝ) + 3 / 2) / ρ
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hX := hnormDiv x a ha hx hxpos hscaleX
  have hY := hnormDiv y b hb hy hypos hscaleY
  have hZ := hnormDiv (fun i => (x i + y i) / 2) ((a + b) / 2) (by positivity)
    (fun i => ⟨by linarith [(hx i).1, (hy i).1], by linarith [(hx i).2, (hy i).2]⟩)
    (fun i => by linarith [hxpos i, hypos i]) (((hscaleX.add hscaleY).div_const 2).congr fun i => by ring)
  have hval : (c ^ 2 / ((a + b) / 2)) ^ 2 / (c ^ 2 / a * (c ^ 2 / b)) = ratioWallisFactor k := by
    dsimp [a, b, ratioWallisFactor]
    have hsum : ((k : ℝ) + 1 / 2) / ρ + ((k : ℝ) + 3 / 2) / ρ = 2 * ((k : ℝ) + 1) / ρ := by ring
    rw [hsum]; have : c ≠ 0 := by linarith
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hρ.ne']; ring
  have hwpos : 0 < ratioWallisFactor k := by
    have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    unfold ratioWallisFactor; nlinarith [div_le_self (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2) h1]
  have hquot : Tendsto (fun i => ‖M c (z ((x i + y i) / 2))‖ ^ 2 / (‖M c (z (x i))‖ * ‖M c (z (y i))‖)) l (𝓝 (ratioWallisFactor k)) := by
    have h := (hZ.pow 2).div (hX.mul hY) (by positivity)
    rw [hval] at h
    exact h.congr fun i => by
      dsimp; field_simp [hN i, norm_ne_zero_iff.2 (ratio_M_ne_zero hc (x i)), norm_ne_zero_iff.2 (ratio_M_ne_zero hc (y i))]
  refine ((Real.continuousAt_log hwpos.ne').tendsto.comp hquot).congr fun i => ?_
  dsimp [Function.comp_def, ratioEll]
  rw [Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.2 (ratio_M_ne_zero hc _)))
      (mul_ne_zero (norm_ne_zero_iff.2 (ratio_M_ne_zero hc _)) (norm_ne_zero_iff.2 (ratio_M_ne_zero hc _))),
    Real.log_pow, Real.log_mul (norm_ne_zero_iff.2 (ratio_M_ne_zero hc _)) (norm_ne_zero_iff.2 (ratio_M_ne_zero hc _))]; ring

lemma ratio_wallis_limit_of_log_bounds (t : ℕ → ℕ) (v : ℕ → ℕ → ℝ) (C : ℝ)
    (hpoint : ∀ k, Tendsto (fun i => v i k) atTop (𝓝 (Real.log (ratioWallisFactor k))))
    (hzero : ∀ i k, t i ≤ k → v i k = 0)
    (hbound : ∀ᶠ i in atTop, ∀ k, ‖v i k‖ ≤ C / ((k : ℝ) + 1) ^ 2) :
    Tendsto (fun i => Real.exp (∑ k ∈ range (t i), v i k)) atTop (𝓝 (2 / Real.pi)) := by
  have hdom : Summable fun k : ℕ => C / ((k : ℝ) + 1) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))).mul_left C
  have hlogSum : Summable fun k => Real.log (ratioWallisFactor k) :=
    Summable.of_norm_bounded hdom fun k => le_of_tendsto (hpoint k).norm (hbound.mono fun i hi => hi k)
  have hwpos (k : ℕ) : 0 < ratioWallisFactor k := by
    have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    unfold ratioWallisFactor; nlinarith [div_le_self (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 2) h1]
  have hwallis : Tendsto (fun n => ∏ k ∈ range n, ratioWallisFactor k) atTop (𝓝 (2 / Real.pi)) := by
    have ht := (Real.tendsto_euler_sin_prod (1 / 2)).div_const (Real.pi * (1 / 2))
    rw [show Real.sin (Real.pi * (1 / 2)) / (Real.pi * (1 / 2)) = 2 / Real.pi by rw [mul_one_div, Real.sin_pi_div_two]; field_simp] at ht
    exact ht.congr fun n => by unfold ratioWallisFactor; field_simp [Real.pi_ne_zero]
  have hlogVal : Real.exp (∑' k, Real.log (ratioWallisFactor k)) = 2 / Real.pi :=
    tendsto_nhds_unique (((Real.continuous_exp.tendsto _).comp hlogSum.hasSum.tendsto_sum_nat).congr fun n => by
      dsimp; rw [Real.exp_sum]; exact prod_congr rfl fun k _ => Real.exp_log (hwpos k)) hwallis
  have ht := (Real.continuous_exp.tendsto _).comp (tendsto_tsum_of_dominated_convergence hdom hpoint hbound)
  rw [hlogVal] at ht
  exact ht.congr fun i => by
    dsimp; congr 1; exact tsum_eq_sum fun k hk => hzero i k (Nat.le_of_not_gt fun h => hk (mem_range.2 h))

end PottsDiscontinuity.Bethe
