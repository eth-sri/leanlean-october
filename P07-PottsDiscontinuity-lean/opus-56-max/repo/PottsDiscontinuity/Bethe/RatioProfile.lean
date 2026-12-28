module

public import PottsDiscontinuity.BetheAnsatz.Scattering

/-! # The logarithmic spectral profile and its singular derivative

The value at zero is the total Lean value of the original spectral formula;
all differential assertions are on the punctured fundamental interval.
-/

@[expose] public section

open Set Complex
open scoped Topology

namespace PottsDiscontinuity.Bethe

open BetheAnsatz

/-- The source's `ℓ(x)=log |M(e^{ix})|`. -/
noncomputable def ratioEll (c x : ℝ) : ℝ := Real.log ‖M c (z x)‖

/-- Squared modulus of the numerator of `M`, in a manifestly positive form. -/
noncomputable def ratioNumerator (c x : ℝ) : ℝ :=
  (c ^ 2 - 2) ^ 2 + 2 * (c ^ 2 - 1) * (1 + x.cos)

/-- The classical derivative off zero, extended by its total rational value at zero. -/
noncomputable def ratioEllPrime (c x : ℝ) : ℝ :=
  -(c ^ 2 - 1) * x.sin / ratioNumerator c x -
    x.sin / (2 * (1 - x.cos))

theorem ratio_numerator_pos {c : ℝ} (hc : 2 < c) (x : ℝ) :
    0 < ratioNumerator c x := by
  have hc2 : 4 < c ^ 2 := by nlinarith
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (by grind [mul_nonneg, Real.neg_one_le_cos])

theorem ratio_one_sub_cos_lower {x : ℝ} (hx : x ∈ Icc (-Real.pi) Real.pi) :
    2 * x ^ 2 / Real.pi ^ 2 ≤ 1 - x.cos := by
  have hxhalf : |x / 2| ≤ Real.pi / 2 := by
    grind
  have hsq := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr (Real.mul_abs_le_abs_sin hxhalf)
  rw [mul_pow, div_pow, sq_abs] at hsq
  have hsin := Real.sin_sq_eq_half_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hsin
  field_simp at hsq
  rw [sq_abs, hsin] at hsq
  apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
  linarith

theorem ratio_one_sub_cos_pos {x : ℝ} (hx : x ∈ Icc (-Real.pi) Real.pi) (hx0 : x ≠ 0) :
    0 < 1 - x.cos := lt_of_lt_of_le (by positivity)
    (ratio_one_sub_cos_lower hx)

theorem ratio_normSq_M {c x : ℝ} (hx : z x ≠ 1) :
    Complex.normSq (M c (z x)) = ratioNumerator c x / (2 * (1 - x.cos)) := by
  have hden : 1 - z x ≠ 0 := by grind
  have hM : M c (z x) = (1 - c ^ 2 - z x) / (1 - z x) := by
    unfold M
    field_simp
    ring
  rw [hM, Complex.normSq_div]
  have hz : z x = x.cos + x.sin * I := exp_I_mul_ofReal x
  rw [hz]
  have hsin := x.sin_sq_add_cos_sq
  simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
    one_re, one_im, ofReal_re, ofReal_im, pow_two, I_re, I_im, mul_zero, zero_mul,
    mul_one, zero_add, add_zero, sub_zero, zero_sub]
  grind [ratioNumerator]

theorem ratio_ell_eq_logs {c x : ℝ} (hc : 2 < c)
    (hx : x ∈ Ioo (-Real.pi) Real.pi) (hx0 : x ≠ 0) :
    ratioEll c x = (1 / 2) * Real.log (ratioNumerator c x) -
      (1 / 2) * Real.log (2 * (1 - x.cos)) := by
  have hn := ratio_numerator_pos hc x
  have hd := ratio_one_sub_cos_pos (Ioo_subset_Icc_self hx) hx0
  grind [ratio_normSq_M, z_ne_one, Complex.normSq_eq_norm_sq, Real.log_pow, Real.log_div, ratioEll]

theorem ratio_hasDerivAt_ell {c x : ℝ} (hc : 2 < c)
    (hx : x ∈ Ioo (-Real.pi) Real.pi) (hx0 : x ≠ 0) :
    HasDerivAt (ratioEll c) (ratioEllPrime c x) x := by
  have hd := ratio_one_sub_cos_pos (Ioo_subset_Icc_self hx) hx0
  have hnum : HasDerivAt (ratioNumerator c) (-2 * (c ^ 2 - 1) * x.sin) x := by
    convert (((x.hasDerivAt_cos.const_add 1).const_mul
        _).const_add _) using 1
    · rfl
    ring
  have hden : HasDerivAt (fun y => 2 * (1 - y.cos)) (2 * x.sin) x := by
    convert (x.hasDerivAt_cos.const_sub 1).const_mul 2 using 1
    ring
  apply ((((hnum.log (ratio_numerator_pos hc x).ne').const_mul (1 / 2)).sub
      ((hden.log (by grind)).const_mul (1 / 2))).congr_deriv (by
      unfold ratioEllPrime
      ring)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2, eventually_ne_nhds hx0] with y hy hy0
  simp_all [ratio_ell_eq_logs]

/-- A global bound for the derivative with its simple singularity removed. -/
theorem ratio_ellPrime_weighted_bound {c : ℝ} (hc : 2 < c)
    {x : ℝ} (hx : x ∈ Icc (-Real.pi) Real.pi) :
    |x * ratioEllPrime c x| ≤
      Real.pi * (c ^ 2 - 1) / (c ^ 2 - 2) ^ 2 + Real.pi ^ 2 / 4 := by
  have hc2 : 4 < c ^ 2 := by nlinarith
  have ha0 : 0 < (c ^ 2 - 2) ^ 2 := sq_pos_of_pos (by linarith)
  have ha := ratio_numerator_pos hc x
  have hxabs : |x| ≤ Real.pi := by grind
  by_cases hx0 : x = 0
  · subst x
    simp 
    exact add_nonneg (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) ha0.le) (by positivity)
  have hd := ratio_one_sub_cos_pos hx hx0
  have hfirst : |-(c ^ 2 - 1) * x.sin / ratioNumerator c x| ≤
      (c ^ 2 - 1) / (c ^ 2 - 2) ^ 2 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos ha, abs_of_pos (by linarith)]
    calc
      _ ≤ (c ^ 2 - 1) / ratioNumerator c x := by
        apply div_le_div_of_nonneg_right _ ha.le
        nlinarith  [x.abs_sin_le_one, hc2]
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) ha0 (by
        unfold ratioNumerator
        have hs : 0 ≤ 2 * (c ^ 2 - 1) * (1 + Real.cos x) :=
          by grind [mul_nonneg, Real.neg_one_le_cos]
        linarith)
  have hfirstx : |x * (-(c ^ 2 - 1) * x.sin / ratioNumerator c x)| ≤
      Real.pi * (c ^ 2 - 1) / (c ^ 2 - 2) ^ 2 := by
    rw [abs_mul]
    calc
      _ ≤ Real.pi * ((c ^ 2 - 1) / (c ^ 2 - 2) ^ 2) :=
        by gcongr
      _ = _ := by ring
  have hsecondx : |x * (x.sin / (2 * (1 - x.cos)))| ≤ Real.pi ^ 2 / 4 := by
    rw [← mul_div_assoc, abs_div, abs_mul, abs_of_pos (mul_pos (by norm_num) hd)]
    apply (div_le_iff₀ (by positivity)).mpr
    have hsin : |x| * |x.sin| ≤ x ^ 2 := by
      grind [mul_le_mul_of_nonneg_left, Real.abs_sin_le_abs, pow_two, sq_abs]
    have hcos := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mp (ratio_one_sub_cos_lower hx)
    linarith
  grind [ratioEllPrime, mul_sub]

theorem ratio_continuousAt_ellPrime {c x : ℝ} (hc : 2 < c)
    (hx : x ∈ Icc (-Real.pi) Real.pi) (hx0 : x ≠ 0) :
    ContinuousAt (ratioEllPrime c) x := by
  have hn : (c ^ 2 - 2) ^ 2 + 2 * (c ^ 2 - 1) * (1 + x.cos) ≠ 0 :=
    (ratio_numerator_pos hc x).ne'
  have hd  :=
    mul_ne_zero two_ne_zero (ratio_one_sub_cos_pos hx hx0).ne'
  unfold ratioEllPrime ratioNumerator
  fun_prop

end PottsDiscontinuity.Bethe
