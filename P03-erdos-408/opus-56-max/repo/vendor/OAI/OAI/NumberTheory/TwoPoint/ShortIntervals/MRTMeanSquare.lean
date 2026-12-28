module

public import OAI.NumberTheory.TwoPoint.ShortIntervals.MRTMeanSquareKernel
public import OAI.NumberTheory.TwoPoint.ShortIntervals.MRTMeanSquareRows

@[expose] public section

namespace OAI.TwoPointCorrelations

open Complex MeasureTheory Finset Set

open scoped ComplexConjugate

noncomputable def mrtExponentialPolynomial {ι } (S)
    (a : ι → ℂ) (freq : ι → ℝ) (t)  :=
  ∑ i ∈ S, a i * Complex.exp ((freq i * t : ℝ) * Complex.I)

lemma mrt_phase_pair (x y : ℝ) :
    Complex.exp (x * Complex.I) *
        conj (Complex.exp (y * Complex.I)) =
      Complex.exp ((x - y : ℝ) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I, ofReal_sub]
  ring

variable {ι : Type*} (S : Finset ι)

lemma mrt_weighted_square_expansion
    (a) (freq) (T t) :
    (Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2 : ℝ) =
      ∑ i ∈ S, ∑ j ∈ S,
        a i * conj (a j) * mrtMeanSquareKernel T (freq i - freq j) t := by
  rw [ofReal_mul, ofReal_pow, ← Complex.mul_conj']
  simp only [mrtExponentialPolynomial, map_sum, sum_mul, mul_sum]
  rw [sum_comm (s := S) (t := S)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [map_mul]
  have hp := mrt_phase_pair (freq i * t) (freq j * t)
  dsimp only [mrtMeanSquareKernel]
  grind

/-- A symmetric positive kernel is bounded on the squared norm by its
largest row sum.  The numerical row estimate is proved separately. -/
lemma mrt_symmetric_row_bound (K : ι → ι → ℝ)
    (v : ι → ℝ) (C) (hK : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (hsymm : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, K i j ≤ C) :
    ∑ i ∈ S, ∑ j ∈ S, v i * v j * K i j ≤ C * ∑ i ∈ S, v i ^ 2 := by
  calc
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (hK i hi j hj)
      nlinarith [sq_nonneg (v i - v j)]
    _ = _ := show ∑ i ∈ S, ∑ j ∈ S, (v i ^ 2 + v j ^ 2) / 2 * K i j = ∑ i ∈ S, v i ^ 2 * ∑ j ∈ S, K i j by
        simp only [add_div, add_mul, sum_add_distrib]
        rw [sum_comm (s := S) (t := S) (f := fun i j => v j ^ 2 / 2 * K i j)]
        simp only [← mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        have hk : ∑ j ∈ S, K j i = ∑ j ∈ S, K i j :=
          sum_congr rfl fun j hj => hsymm j hj i hi
        grind
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, mul_comm]

variable (a : ι → ℂ) (freq : ι → ℝ) {T : ℝ}

theorem mrt_weighted_mean_square_of_rows {C } (hT : 0 < T)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, 2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2) ≤ C) :
    ∫ t : ℝ, Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2 ≤
      C * ∑ i ∈ S, ‖a i‖ ^ 2 := by
  apply (show ∫ t : ℝ, Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2 ≤ ∑ i ∈ S, ∑ j ∈ S, ‖a i‖ * ‖a j‖ * (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) by
      rw [show ∫ t : ℝ, Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2 = ∑ i ∈ S, ∑ j ∈ S, (a i * conj (a j)).re * (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2)) by
          have he : ∫ t : ℝ, ((Real.exp (-|t| / T) *
              ‖mrtExponentialPolynomial S a freq t‖ ^ 2 : ℝ) : ℂ) =
              ∑ i ∈ S, ∑ j ∈ S, a i * conj (a j) *
                ((2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2) : ℝ) : ℂ) := by
            simp_rw [mrt_weighted_square_expansion]
            rw [integral_finsetSum]
            · apply sum_congr rfl
              intro i _
              rw [integral_finsetSum]
              · apply sum_congr rfl
                intro j _
                rw [integral_const_mul, integral_mrtMeanSquareKernel hT]
              · intro j _
                exact (mrtMeanSquareKernel_integrable hT (freq i - freq j)).const_mul _
            · intro i _
              apply integrable_finsetSum
              intro j _
              exact (mrtMeanSquareKernel_integrable hT (freq i - freq j)).const_mul _
          rw [integral_complex_ofReal] at he
          have hr := congrArg Complex.re he
          simpa only [ofReal_re, Complex.re_sum, mul_re, ofReal_im, mul_zero, sub_zero] using hr]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa  using Complex.re_le_norm (a i * conj (a j))).trans
  apply mrt_symmetric_row_bound S _ _ C
    (fun _ _ _ _ => by positivity) _ hrow
  grind

lemma mrt_unweighted_mean_square_le (hT : 0 < T) :
    ∫ t in -T..T, ‖mrtExponentialPolynomial S a freq t‖ ^ 2 ≤
      Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial S a freq t‖ ^ 2 := by
  have hf := (show Continuous (mrtExponentialPolynomial S a freq) by
      unfold mrtExponentialPolynomial
      fun_prop).norm.pow 2
  have hb : -T ≤ T := by linarith
  calc
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hb (hf.intervalIntegrable (-T) T)
        ((continuous_const.mul (by exact (Real.continuous_exp.comp (continuous_abs.neg.div_const T)).mul hf)).intervalIntegrable (-T) T)
      intro t ht
      have he : 1 ≤ Real.exp 1 * Real.exp (-|t| / T) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by
            have := (div_le_one hT).mpr (abs_le.mpr ht)
            grind)
      change ‖mrtExponentialPolynomial S a freq t‖ ^ 2 ≤
        Real.exp 1 * (Real.exp (-|t| / T) * ‖mrtExponentialPolynomial S a freq t‖ ^ 2)
      nlinarith
    _ = Real.exp 1 * ∫ t in -T..T, Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial S a freq t‖ ^ 2 := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [intervalIntegral.integral_of_le hb]
      exact setIntegral_le_integral (by
          have hi : Integrable (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
              a i * conj (a j) * mrtMeanSquareKernel T (freq i - freq j) t) := by
            apply integrable_finsetSum
            intro i _
            apply integrable_finsetSum
            intro j _
            exact (mrtMeanSquareKernel_integrable hT (freq i - freq j)).const_mul _
          have he : (fun t : ℝ => ∑ i ∈ S, ∑ j ∈ S,
              a i * conj (a j) * mrtMeanSquareKernel T (freq i - freq j) t) =
              fun t => ((Real.exp (-|t| / T) *
                ‖mrtExponentialPolynomial S a freq t‖ ^ 2 : ℝ) : ℂ) := by
            funext t
            exact (mrt_weighted_square_expansion S a freq T t).symm
          rw [he] at hi
          simpa only [RCLike.re_to_complex, ofReal_re] using hi.re) (Filter.Eventually.of_forall fun t => by positivity)
