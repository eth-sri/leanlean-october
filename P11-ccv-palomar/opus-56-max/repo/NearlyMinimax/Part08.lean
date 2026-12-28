module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part02
public import NearlyMinimax.Part03
public import NearlyMinimax.Part05
public import NearlyMinimax.Part07

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
open Polynomial
/-- Leibniz and the binomial theorem give a count-power derivative bound
for a genuine finite product, without an exponential in the count. -/
theorem polynomial_product_iterate_derivative_abs_bound [DecidableEq ι]
    (s) (P : ι → ℝ[X]) (b z) (hb : 0 ≤ b)
    (hP : ∀ i ∈ s, ∀ r, |(derivative^[r] (P i)).eval z| ≤ b ^ r) :
    ∀ r, |(derivative^[r] (∏ i ∈ s, P i)).eval z| ≤ (s.card * b) ^ r := by
  induction s using Finset.induction_on with
  | empty =>
    intro r
    by_cases hr : r = 0
    · simp_all
    · rw [Finset.prod_empty, iterate_derivative_one (Nat.pos_of_ne_zero hr)]
      simp
  | @insert i s hi ih =>
    intro r
    rw [Finset.prod_insert hi, iterate_derivative_mul, eval_finsetSum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
          (b ^ (r - k) * (((s.card : ℝ) * b) ^ k)) := by
        apply Finset.sum_le_sum
        intro k hk
        simp
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul (by grind)
          (by grind)
          (abs_nonneg _) (by positivity)
      _ = (((s.card : ℝ) * b) + b) ^ r := by
        rw [add_pow]
        grind
      _ = (((insert i s : Finset ι).card : ℝ) * b) ^ r := by
        rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        ring

theorem polynomial_iteratedDerivWithin_eval (P r z)
    (hz : z ∈ Icc 0 1) :
    iteratedDerivWithin r P.eval (Icc (0 : ℝ) 1) z =
      (derivative^[r] P).eval z := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))]
  · exact congrFun ((by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext z
      simp : iteratedDeriv r P.eval = (derivative^[r] P).eval)) z
  · exact (P.contDiff_aeval r).contDiffAt
  tauto

/-- Coefficient truncation is exactly the analytic Taylor polynomial at
zero, including its one-sided endpoint derivatives. -/
def polynomialResponseTaylor (q) (P : ℝ[X]) :=
  ∑ k ∈ Finset.range (2 * q + 2), monomial k (P.coeff k)

theorem polynomial_response_taylor_eval (q P z) :
    (polynomialResponseTaylor q P).eval z =
      taylorWithinEval P.eval (2 * q + 1) (Icc 0 1) 0 z := by
  rw [taylor_within_apply]
  simp [polynomialResponseTaylor, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [polynomial_iteratedDerivWithin_eval P k 0 (by norm_num), ← coeff_zero_eq_eval_zero,
    coeff_iterate_derivative]
  simp [Nat.descFactorial_self]
  field_simp

/-- First and second formal line derivatives are the actual ternary
derivatives; all subsequent ones vanish. -/
theorem ternary_line_derivative_eval (a f V δ z y) :
    (ternaryLinePolynomial a f V δ y).derivative.eval z =
      δ * ternaryMeanDerivative a (f + z * δ) y := by
  have h := (ternary_hasDerivAt_mean a (f + z * δ) V y).comp z
    (((hasDerivAt_id z).mul_const δ).const_add f)
  have he := (ternaryLinePolynomial a f V δ y).hasDerivAt z
  simp [ternary_line_polynomial_eval] at he
  exact he.unique (h.congr_deriv (by ring))

theorem ternary_line_iterate_derivative_abs_bound (a f V δ η ρ B z y) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hB : 1 ≤ B) (hMean : (2 * ρ + a) / a ^ 2 ≤ B)
    (hSecond : 2 / a ^ 2 ≤ B) (hf : |f + z * δ| ≤ ρ)
    (hp : ∀ u, 0 ≤ ternaryMass a (f + z * δ) V u) (hδ : |δ| ≤ 2 * η) :
    ∀ r, |(derivative^[r] (ternaryLinePolynomial a f V δ y)).eval z| ≤
      (2 * η * B) ^ r := by
  intro r
  rcases r with _ | _ | _ | r
  · rw [Function.iterate_zero_apply, ternary_line_polynomial_eval, abs_of_nonneg (hp y)]
    exact ternary_mass_le_one a _ V ha.ne' hp y
  · rw [Function.iterate_one, ternary_line_derivative_eval, abs_mul]
    apply (mul_le_mul hδ ((ternary_mean_derivative_abs_bound a _ ρ ha hρ hf y).trans hMean)
      (abs_nonneg _) (by positivity)).trans_eq
    ring
  · rw [Function.iterate_succ_apply', Function.iterate_one, (by
    have h := ((ternary_hasDerivAt_mean_derivative a _ y).comp z
      (((hasDerivAt_id z).mul_const δ).const_add f)).const_mul δ
    have he := (ternaryLinePolynomial a f V δ y).derivative.hasDerivAt z
    simp [ternary_line_derivative_eval] at he
    exact he.unique (by grind) : (ternaryLinePolynomial a f V δ y).derivative.derivative.eval z =
    δ ^ 2 * ternaryMeanSecondDerivative a y), abs_mul, abs_of_nonneg (sq_nonneg δ)]
    have hSB : 2 / a ^ 2 ≤ B ^ 2 := by nlinarith
    exact (mul_le_mul (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) hδ 2) ((ternary_mean_second_derivative_abs_bound a ha y).trans hSB)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [iterate_derivative_eq_zero (((by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      exact max_le (by simp) ((natDegree_monomial_le _).trans (by norm_num))
    · exact natDegree_monomial_le _ : (ternaryLinePolynomial a f V δ y).natDegree ≤ 2)).trans_lt
      (by omega)), eval_zero, abs_zero]
    positivity

/-- The scalar response error at every count has the true fixed high
power of the signal amplitude, with a count-polynomial prefactor. -/
theorem response_scalar_high_order_remainder (q) (hq : 1 ≤ q) (n a V η ρ B f δ y)
    (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hMean : (2 * ρ + a) / a ^ 2 ≤ B) (hSecond : 2 / a ^ 2 ≤ B)
    (hf : ∀ z ∈ Icc 0 1, ∀ i, |f i + z * δ i| ≤ ρ)
    (hp : ∀ z ∈ Icc 0 1, ∀ i u, 0 ≤ ternaryMass a (f i + z * δ i) V u)
    (hδ : ∀ i, |δ i| ≤ 2 * η) :
    |∑ j : Fin _, responseWeight q j *
      ∏ i, ternaryMass a (f i + responseNode q j * δ i) V (y i) -
      (responseLinePolynomial n a V f δ y).coeff 2| ≤
      (∑ j : Fin _, |responseWeight q j|) *
        (n * (2 * η * B)) ^ (2 * q + 2) := by
  simp [← response_line_polynomial_eval]
  have polynomial_response_extraction_remainder (P B) (hB : 0 ≤ B) (hderiv : ∀ z ∈ Icc 0 1,
      |(derivative^[2 * q + 2] P).eval z| ≤ B) : |∑ j : Fin _, responseWeight q j * P.eval (responseNode q j) -
    P.coeff 2| ≤ (∑ j : Fin _, |responseWeight q j|) * B := by
    rw [← (by
      have hdeg : (polynomialResponseTaylor q P).natDegree ≤ 2 * q + 1 := by
        apply natDegree_sum_le_of_forall_le
        intro k hk
        exact (natDegree_monomial_le _).trans (by grind)
      rw [response_rule_exact q _ (degree_le_natDegree.trans_lt (by exact_mod_cast
          (by omega)))]
      simp only [polynomialResponseTaylor, finsetSum_coeff, coeff_monomial]
      simp [show 2 < 2 * q + 2 by omega] : ∑ j : Fin _, responseWeight q j *
      (polynomialResponseTaylor q P).eval (responseNode q j) = P.coeff 2), ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j : Fin _, |responseWeight q j| * B := by
        apply Finset.sum_le_sum
        intro j hj
        rw [← mul_sub, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [polynomial_response_taylor_eval]
        have hsmooth : ContDiff ℝ (2 * q + 1 + 1) P.eval := P.contDiff_aeval _
        have h := taylor_mean_remainder_bound (n := 2 * q + 1)
          (by simp) hsmooth.contDiffOn (responseNode_mem_unit q j)
          fun z hz => by
            rw [polynomial_iteratedDerivWithin_eval P _ z hz]
            exact hderiv z hz
        rw [Real.norm_eq_abs, sub_zero] at h
        apply h.trans
        have hz := responseNode_mem_unit q j
        have hpow : responseNode q j ^ (2 * q + 1 + 1) ≤ 1 :=
          pow_le_one₀ hz.1 hz.2
        apply (div_le_self (mul_nonneg hB (pow_nonneg hz.1 _)) (by
          exact_mod_cast by grind)).trans
        nlinarith
      _ = _ := by rw [Finset.sum_mul]
  apply polynomial_response_extraction_remainder _ _ (by positivity)
  intro z hz
  simpa [responseLinePolynomial] using
    polynomial_product_iterate_derivative_abs_bound Finset.univ
      (fun i => ternaryLinePolynomial a _ V _ (y i))
      _ z (by positivity)
      (by grind [ternary_line_iterate_derivative_abs_bound]) (2 * q + 2)

section SpatialRemainder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The genuine Hessian contraction, represented by its polynomial
quadratic coefficient. -/
def highResponseQuadraticAction (C a V η A g w φ) (c : ι → ℝ)
    (y : Fin n → Fin 3) :=
  covarianceAction C A fun v =>
    (responseLinePolynomial n a V (coefficientRegression η g w φ c)
      (coefficientDirection η w φ c v) y).coeff 2

omit [DecidableEq ι] in
theorem coefficient_regression_reset_abs_le {n : ℕ} (C η ρ : ℝ)
    (hη : 0 ≤ η) (hηρ : η ≤ ρ / 2) (g w : Fin n → ℝ)
    (φ : Fin n → ι → ℝ) (c v : ι → ℝ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1)
    (hc : ∑ k, |c k| ≤ C⁻¹) (hv : ∑ k, |v k| ≤ C⁻¹)
    (hg : ∀ i, |g i| ≤ ρ / 2) (hw : ∀ i, |w i| ≤ 1)
    (hφ : ∀ v : ι → ℝ, (∑ k, |v k|) ≤ C⁻¹ → ∀ i, |∑ k, φ i k * v k| ≤ 1)
    (i : Fin n) :
    |coefficientRegression η g w φ c i + z * coefficientDirection η w φ c v i| ≤ ρ := by
  rw [← congrFun (coefficientRegression_reset η g w φ c v z) i]
  have hprof := hφ _ (coefficientReset_mem_ball C c v z hz hc hv) i
  change |g i + η * w i * ∑ k, φ i k * coefficientReset c v z k| ≤ ρ
  have hm : |η * w i| ≤ η := by
    rw [abs_mul, abs_of_nonneg hη]
    exact (mul_le_mul_of_nonneg_left (hw i) hη).trans_eq (mul_one η)
  have hpterm : |η * w i * ∑ k, φ i k * coefficientReset c v z k| ≤ η := by
    simpa using (mul_le_mul hm hprof (abs_nonneg _) hη).trans_eq (mul_one η)
  grind

/-- A fixed budget determined only by the ternary neighborhood. -/
def highResponseDerivativeBudget (a ρ : ℝ) :=
  max 1 (max ((2 * ρ + a) / a ^ 2) (2 / a ^ 2))

theorem highResponseDerivativeBudget_guards (a ρ) :
    1 ≤ highResponseDerivativeBudget a ρ ∧
    (2 * ρ + a) / a ^ 2 ≤ highResponseDerivativeBudget a ρ ∧
    2 / a ^ 2 ≤ highResponseDerivativeBudget a ρ := ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- The actual response Taylor defect. -/
def highResponseDefect (q C a V η A g w φ) (c : ι → ℝ)
    (y : Fin n → Fin 3) :=
  responseMatrixAction q C A c (fun c => highResponseProduct a V η g w φ c y) -
    highResponseQuadraticAction C a V η A g w φ c y

/-- Actual cardinal heat identity with the full response remainder at
every count, rather than a truncated count hypothesis. -/
theorem high_response_matrix_heat_with_defect (q C a V η A) (hC : C ≠ 0) (hA : ∀ i j, A i j = A j i)
    (g w φ) (c : ι → ℝ)
    (y) (d : Fin n → ℝ)
    (hdiag : ∀ i l, spatialFrameCovariance A φ i l = if i = l then d i else 0) :
    responseMatrixAction q C A c (fun c => highResponseProduct a V η g w φ c y) =
      η ^ 2 * ∑ i, w i ^ 2 * d i * highResponseVarianceTerm a V η g w φ c y i +
        highResponseDefect q C a V η A g w φ c y := by
  unfold highResponseDefect
  rw [(by
    rw [(by
      unfold highResponseQuadraticAction responseMatrixAction
      apply congrArg _
      funext v
      simp [highResponseProduct, coefficientRegression_reset]
      exact (response_line_rule_exact n n a V _ _ y le_rfl).symm : highResponseQuadraticAction C a V η A g w φ c y =
      responseMatrixAction n C A c fun c => highResponseProduct a V η g w φ c y)]
    exact high_response_matrix_heat n le_rfl C a V η A hC hA g w φ c y d hdiag : highResponseQuadraticAction C a V η A g w φ c y =
    η ^ 2 * ∑ i, w i ^ 2 * d i * highResponseVarianceTerm a V η g w φ c y i)]
  ring

/-- The remainder constant is explicit and independent of count and
frame dimension. -/
def highResponseRemainderConstant (q C a ρ) :=
  2 * C ^ 2 * (∑ j : Fin _, |responseWeight q j|) *
    (2 * highResponseDerivativeBudget a ρ) ^ (2 * q + 2)

theorem high_response_defect_abs_bound (q) (hq : 1 ≤ q)
    (C a V η ρ) (hC : 0 < C) (ha : 0 < a)
    (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ / 2)
    (A g w φ c) (y : Fin n → Fin 3)
    (hc : ∑ k, |c k| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ / 2) (hw : ∀ i, |w i| ≤ 1)
    (hφ : ∀ v : ι → ℝ, ∑ k, |v k| ≤ C⁻¹ → ∀ i, |∑ k, φ i k * v k| ≤ 1)
    (hp : ∀ f, |f| ≤ ρ → ∀ u, 0 ≤ ternaryMass a f V u) :
    |highResponseDefect q C a V η A g w φ c y| ≤
      highResponseRemainderConstant q C a ρ * (∑ k, ∑ l, |A k l|) *
        n ^ (2 * q + 2) * η ^ (2 * q + 2) := by
  obtain ⟨hB, hMean, hSecond⟩ := highResponseDerivativeBudget_guards a ρ
  apply ((by
    unfold responseMatrixAction highResponseQuadraticAction
    rw [show covarianceAction C A
        _ -
        covarianceAction C A
          _ =
        covarianceAction C A fun v =>
          ∑ j : Fin _, responseWeight q j *
            highResponseProduct a V η g w φ (coefficientReset c v (responseNode q j)) y -
          (responseLinePolynomial n a V (coefficientRegression η g w φ c)
            (coefficientDirection η w φ c v) y).coeff 2 by
      simp only [covarianceAction, mul_sub, Finset.sum_sub_distrib]]
    apply covarianceAction_abs_le
    intro k l s t
    let v := covarianceAtom C k l s t
    have hv := covarianceAtom_mem_ball C hC k l s t
    simp [highResponseProduct, coefficientRegression_reset]
    apply response_scalar_high_order_remainder q hq n a V η ρ (highResponseDerivativeBudget a ρ) _ _ y
      ha hη hρ hB hMean hSecond
    · exact fun z hz i => coefficient_regression_reset_abs_le C η ρ hη hηρ g w φ c v z hz
        hc hv hg hw hφ i
    · exact fun z hz i u => hp _
        (coefficient_regression_reset_abs_le C η ρ hη hηρ g w φ c v z hz hc hv hg hw hφ i) u
    · have coefficient_direction_abs_le (i : Fin n) : |coefficientDirection η w φ c v i| ≤ 2 * η := by
        have hprof : |∑ k, φ i k * (v k - c k)| ≤ 2 := by
          simp [mul_sub]
          exact (abs_sub _ _).trans (by linarith [hφ v hv i, hφ c hc i])
        have hm : |η * w i| ≤ η := by
          rw [abs_mul, abs_of_nonneg hη]
          exact (mul_le_mul_of_nonneg_left (hw i) hη).trans_eq (mul_one η)
        change |η * w i * ∑ k, φ i k * (v k - c k)| ≤ 2 * η
        simpa using (mul_le_mul hm hprof (abs_nonneg _) hη).trans_eq (by ring)
      exact coefficient_direction_abs_le : |responseMatrixAction q C A c (fun c => highResponseProduct a V η g w φ c y) -
    highResponseQuadraticAction C a V η A g w φ c y| ≤
    (2 * C ^ 2 * ∑ k, ∑ l, |A k l|) *
      ((∑ j : Fin _, |responseWeight q j|) *
        (n * (2 * η * (highResponseDerivativeBudget a ρ))) ^ (2 * q + 2)))).trans_eq
  unfold highResponseRemainderConstant
  ring

end SpatialRemainder
end

section
open MvPolynomial
/-- Exactly the finite monomial frame of total degree at most D-1. -/
abbrev HighFrameIndex (d D) :=
  {γ : PolynomialBox d (D - 1) // ∑ r, (γ r).val ≤ D - 1}

def highFrameFeature (x : Covariate d) (γ : HighFrameIndex d D) :=
  ∏ r, (x r / 8) ^ (γ.val r).val

def highFrameCoefficients (P : MvPolynomial _ ℝ)
    (γ : HighFrameIndex d D) := P.coeff (polynomialBoxExponent γ.val)

/-- Exact frame evaluation is proved from polynomial coefficients; no
cardinal evaluation premise is supplied. -/
theorem high_frame_polynomial_evaluation (P)
    (hP : P.totalDegree ≤ D - 1) (x) :
    eval (fun r => x r / 8) P =
      ∑ γ : HighFrameIndex d D, highFrameFeature x γ * highFrameCoefficients P γ := by
  classical
  rw [polynomial_box_evaluation P hP]
  have hzero (γ : PolynomialBox d (D - 1))
      (hγ : ¬ ∑ r, (γ r).val ≤ D - 1) : P.coeff (polynomialBoxExponent γ) = 0 := by
    by_contra hne
    have ht := (le_totalDegree (mem_support_iff.mpr hne)).trans hP
    rw [Finsupp.sum_fintype _ _ (by simp)] at ht
    tauto
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun γ : PolynomialBox d (D - 1) => ∑ r, (γ r).val ≤ D - 1)
    fun γ => P.coeff (polynomialBoxExponent γ) * ∏ r, (x r / 8) ^ (γ r).val
  have hc : ∑ γ : {γ : PolynomialBox d (D - 1) // ¬ ∑ r, (γ r).val ≤ D - 1},
      P.coeff (polynomialBoxExponent γ.val) * ∏ r, (x r / 8) ^ (γ.val r).val = 0 := by
    apply Finset.sum_eq_zero
    grind
  rw [hc, add_zero] at hsplit
  rw [← hsplit]
  congr with γ
  exact mul_comm _ _

def spatialSquaredDistance (x y : Covariate d) := ∑ r, (y r - x r) ^ 2

/-- The numerator of the actual affine cardinal polynomial, in the
scaled coordinates u/8 of the paper's frame. -/
def spatialCardinalAffine (x y : Covariate d) :=
  ∑ r, (C ((y r - x r) * y r) - C (8 * (y r - x r)) * X r)

theorem spatial_cardinal_affine_eval (x y u : Covariate d) :
    eval (fun r => u r / 8) (spatialCardinalAffine x y) =
      ∑ r, (y r - x r) * (y r - u r) := by
  simp only [spatialCardinalAffine, map_sum, map_sub, map_mul, eval_C, eval_X]
  ring

theorem spatial_cardinal_affine_eval_center (x y : Covariate d) :
    eval (fun r => x r / 8) (spatialCardinalAffine x y) = spatialSquaredDistance x y := by
  rw [spatial_cardinal_affine_eval]
  simp [spatialSquaredDistance, pow_two]

theorem spatial_cardinal_affine_degree (x y : Covariate d) :
    (spatialCardinalAffine x y).totalDegree ≤ 1 := by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro r _
  apply (totalDegree_sub _ _).trans
  apply max_le
  · simp only [totalDegree_C]; omega
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

/-- Product over every other observation, including collisions. -/
def spatialCardinalPolynomial (U : Fin n → Covariate d) (i) :=
  ∏ j ∈ Finset.univ.erase i, spatialCardinalAffine (U i) (U j)

theorem spatial_cardinal_polynomial_eval_neighbor
    (U : Fin n → Covariate d) (i j) (hji : j ≠ i) :
    eval (fun r => U j r / 8) (spatialCardinalPolynomial U i) = 0 := by
  rw [spatialCardinalPolynomial, map_prod]
  exact Finset.prod_eq_zero (by grind)
    ((by
      rw [spatial_cardinal_affine_eval]
      simp : eval (fun r => (U j) r / 8) (spatialCardinalAffine (U i) (U j)) = 0))

/-- Squared-distance unary scale density from Appendix A. -/
def spatialUnaryWeight (lam t) (x y : Covariate d) :=
  t * (lam * spatialSquaredDistance x y) ^ 2 *
    Real.exp (-(t * lam * spatialSquaredDistance x y))

def spatialCardinalScale (lam) (t : Fin n → ℝ)
    (U : Fin n → Covariate d) (i) :=
  ∏ j ∈ Finset.univ.erase i,
    t j * lam ^ 2 * Real.exp (-(t j * lam * spatialSquaredDistance (U i) (U j)))

def spatialCardinalWeight (lam) (t : Fin n → ℝ)
    (U : Fin n → Covariate d) (i) :=
  ∏ j ∈ Finset.univ.erase i, spatialUnaryWeight lam (t j) (U i) (U j)

theorem spatial_frame_covariance_rank_one [Fintype κ] [DecidableEq κ]
     (v : κ → ℝ) (S φ) (i l : Fin n) :
    spatialFrameCovariance (fun β β' => S * v β * v β') φ i l =
      S * (∑ β, φ i β * v β) * ∑ β, φ l β * v β := by
  simp [spatialFrameCovariance, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  grind

theorem spatial_frame_covariance_add [Fintype κ] [DecidableEq κ]
     (A B) (φ : Fin n → κ → ℝ) (i l) :
    spatialFrameCovariance (fun β β' => A β β' + B β β') φ i l =
      spatialFrameCovariance A φ i l + spatialFrameCovariance B φ i l := by
  simp [spatialFrameCovariance, mul_add, Finset.sum_add_distrib]

theorem spatial_frame_covariance_sum [Fintype κ] [DecidableEq κ]
     (s) (A : J → κ → κ → ℝ) (φ) (i l : Fin n) :
    spatialFrameCovariance (fun β β' => ∑ j ∈ s, A j β β') φ i l =
      ∑ j ∈ s, spatialFrameCovariance (A j) φ i l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spatialFrameCovariance]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [spatial_frame_covariance_add, ih]

theorem spatial_cardinal_weight_product (lam t)
    (U : Fin n → Covariate d) (i) :
    spatialCardinalScale lam t U i *
      eval (fun r => U i r / 8) (spatialCardinalPolynomial U i) ^ 2 =
      spatialCardinalWeight lam t U i := by
  rw [(by simp [spatialCardinalPolynomial, spatial_cardinal_affine_eval_center] : eval (fun r => U i r / 8) (spatialCardinalPolynomial U i) =
    ∏ j ∈ Finset.univ.erase i, spatialSquaredDistance (U i) (U j)), ← Finset.prod_pow]
  unfold spatialCardinalScale spatialCardinalWeight
  rw [← Finset.prod_mul_distrib]
  congr! with j
  unfold spatialUnaryWeight
  ring
end

section
open MvPolynomial
theorem frameCoefficientL1_sum_monomial_le [Fintype I]
    (e : I → Fin d →₀ ℕ) (c : I → ℝ) :
    frameCoefficientL1 (∑ i, MvPolynomial.monomial (e i) (c i)) ≤ ∑ i, |c i| := by
  classical
  let P := ∑ i, MvPolynomial.monomial (e i) (c i)
  change ∑ β ∈ P.support, |P.coeff β| ≤ _
  calc
    _ ≤ _ := by
      gcongr with β hβ
      rw [MvPolynomial.coeff_sum]
      exact norm_sum_le Finset.univ
        fun i => (MvPolynomial.monomial _ (c i)).coeff β
    _ = ∑ i, ∑ β ∈ P.support, |(MvPolynomial.monomial _ _).coeff β| :=
      Finset.sum_comm
    _ ≤ ∑ i, |c i| := by
      gcongr with i hi
      simp only [MvPolynomial.coeff_monomial, apply_ite abs, abs_zero]
      rw [Finset.sum_ite_eq]
      grind

def highFramePolynomial (c : HighFrameIndex d D → ℝ) :=
  ∑ γ, MvPolynomial.monomial (polynomialBoxExponent γ.val) (c γ)

theorem highFramePolynomial_coefficientL1_le (c : HighFrameIndex d D → ℝ) :
    frameCoefficientL1 (highFramePolynomial c) ≤ ∑ γ, |c γ| :=
  frameCoefficientL1_sum_monomial_le _ _

end

section
attribute [local instance] Classical.propDecidable
section
open Function
abbrev HighRawState (d k D) :=
  (Covariate d → ℝ) × (HighWindowLabels d k → HighFrameIndex d D → ℝ)
end

end

def highCenterRadius (C : ModelConstants d) :=
  min (1 - C.densityLower) (C.densityUpper - 1) / 2

def highCenterMix (C : ModelConstants d) :=
  highCenterRadius C / (2 * (C.densityUpper - C.densityLower))

theorem highCenterRadius_pos (C : ModelConstants d) : 0 < highCenterRadius C :=
  div_pos (lt_min (sub_pos.mpr C.densityLower_lt_one) (sub_pos.mpr C.one_lt_densityUpper))
    (by norm_num)

theorem highCenterRadius_le_margins (C : ModelConstants d) :
    2 * highCenterRadius C ≤ 1 - C.densityLower ∧
      2 * highCenterRadius C ≤ C.densityUpper - 1 := by
  grind [highCenterRadius]

theorem highCenterMix_mem (C : ModelConstants d) :
    0 < highCenterMix C ∧ highCenterMix C < 1 := by
  have hgap : 0 < C.densityUpper - C.densityLower := by
    linarith [C.densityLower_lt_one, C.one_lt_densityUpper]
  have hm := highCenterRadius_le_margins C
  constructor
  · exact div_pos (highCenterRadius_pos C) (by positivity)
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith

def balancedResetAnchor (δ q : ℝ) := (1 - δ * q) / (1 - δ)

theorem balancedResetAnchor_identity (δ q) (hδ : δ < 1) :
    δ * q + (1 - δ) * balancedResetAnchor δ q = 1 := by
  grind [balancedResetAnchor]

theorem balancedResetAnchor_mem (a b r W δ q) (hr : 0 < r)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (ha : a + r ≤ 1) (hb : 1 + r ≤ b)
    (hW : b - a ≤ W) (hδW : δ * W ≤ r / 2) (hq : q ∈ Icc a b) :
    balancedResetAnchor δ q ∈ Icc a b := by
  have hm : (1 - δ) * (balancedResetAnchor δ q - a) ≥ r / 2 ∧
    (1 - δ) * (b - balancedResetAnchor δ q) ≥ r / 2 := by
    have hi := balancedResetAnchor_identity δ q hδ1
    have hl : δ * (q - a) ≤ δ * W := mul_le_mul_of_nonneg_left (by grind) hδ0
    have hu : δ * (b - q) ≤ δ * W := mul_le_mul_of_nonneg_left (by grind) hδ0
    grind
  constructor <;> nlinarith

/-- The manuscript's mixing constant is uniform in M. -/
theorem sourceBalancedResetAnchor_mem (C : ModelConstants d)
    (M q) (hM : 0 < M) (hmargin : 1 / M ≤ highCenterRadius C)
    (hq : q ∈ Icc (C.densityLower + 1 / M) (C.densityUpper - 1 / M)) :
    balancedResetAnchor (highCenterMix C) q ∈
      Icc (C.densityLower + 1 / M) (C.densityUpper - 1 / M) := by
  have hr := highCenterRadius_pos C
  have hδ := highCenterMix_mem C
  have hm := highCenterRadius_le_margins C
  have hg : C.densityUpper - C.densityLower ≠ 0 := by
    linarith
  apply balancedResetAnchor_mem _ _ _
    (C.densityUpper - C.densityLower) _ q hr hδ.1.le hδ.2
  · linarith
  · linarith
  · linarith [one_div_pos.mpr hM]
  · unfold highCenterMix
    field_simp
    linarith
  tauto

def balancedReferenceLaw [MeasurableSpace E] (μ : Measure E) (δ) :=
  ENNReal.ofReal δ • μ.map Sum.inl + ENNReal.ofReal (1 - δ) • Measure.dirac (Sum.inr ())

def balancedIntercept (B : E → ℝ) (δ q : ℝ) : E ⊕ Unit → ℝ :=
  Sum.elim B fun _ => balancedResetAnchor δ q

def balancedSlope (A : E → ℝ) : E ⊕ Unit → ℝ := Sum.elim A fun _ => 0

def balancedActivation (w : E → ℝ) (δ : ℝ) : E ⊕ Unit → ℝ :=
  Sum.elim (fun e => w e / δ) fun _ => 0

theorem balancedReferenceLaw_integral [MeasurableSpace E]
    (μ δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (F : E ⊕ Unit → ℝ) (hF : Measurable F)
    (hFi : Integrable (fun e => F (Sum.inl e)) μ) :
    ∫ e, F e ∂balancedReferenceLaw μ δ =
      δ * ∫ e, F (Sum.inl e) ∂μ + (1 - δ) * F (Sum.inr ()) := by
  rw [balancedReferenceLaw, integral_add_measure
    (((integrable_map_measure hF.aestronglyMeasurable measurable_inl.aemeasurable).mpr hFi).smul_measure ENNReal.ofReal_ne_top) ((integrable_dirac' hF.stronglyMeasurable (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_map measurable_inl.aemeasurable hF.aestronglyMeasurable,
    integral_dirac' _ _ hF.stronglyMeasurable,
    ENNReal.toReal_ofReal hδ0, ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1)]
  rfl

theorem balancedIntercept_measurable [MeasurableSpace E]
    (B : E → ℝ) (hB : Measurable B) (δ q) : Measurable (balancedIntercept B δ q) :=
  hB.sumElim measurable_const

theorem balancedSlope_measurable [MeasurableSpace E]
    (A : E → ℝ) (hA : Measurable A) : Measurable (balancedSlope A) :=
  hA.sumElim measurable_const

theorem balancedActivation_measurable [MeasurableSpace E]
    (w : E → ℝ) (hw : Measurable w) (δ) : Measurable (balancedActivation w δ) :=
  (hw.div_const δ).sumElim measurable_const

theorem balancedIntercept_integral_one [MeasurableSpace E]
    (μ δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (B : E → ℝ) (hB : Measurable B) (hBi : Integrable B μ) :
    ∫ e, balancedIntercept B δ (∫ e, B e ∂μ) e ∂balancedReferenceLaw μ δ = 1 := balancedReferenceLaw_integral μ δ hδ0 hδ1.le _
    (balancedIntercept_measurable B hB _ _) hBi ▸ balancedResetAnchor_identity δ _ hδ1

theorem balancedSlope_integral_zero [MeasurableSpace E]
    (μ δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (A : E → ℝ) (hA : Measurable A) (hAi : Integrable A μ) (hcenter : ∫ e, A e ∂μ = 0) :
    ∫ e, balancedSlope A e ∂balancedReferenceLaw μ δ = 0 := by
  rw [balancedReferenceLaw_integral μ δ hδ0 hδ1 _ (balancedSlope_measurable A hA) hAi]
  simp [balancedSlope, hcenter]

theorem balancedActivation_integral [MeasurableSpace E]
    (μ δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (w) (hw : Measurable w) (F : E ⊕ Unit → ℝ) (hF : Measurable F)
    (hWF : Integrable (fun e => w e * F (Sum.inl e)) μ) :
    ∫ e, balancedActivation w δ e * F e ∂balancedReferenceLaw μ δ =
      ∫ e, w e * F (Sum.inl e) ∂μ := by
  rw [balancedReferenceLaw_integral μ δ hδ.le hδ1 (fun e => balancedActivation w δ e * F e)
    ((balancedActivation_measurable w hw δ).mul hF) (by
    convert hWF.div_const δ using 1
    funext e
    change w e / δ * F _ = w e * F _ / δ
    ring)]
  simp [balancedActivation]
  have he : (fun e => w e / δ * F (Sum.inl e)) =
      fun e => w e * F (Sum.inl e) / δ := by grind
  rw [he, integral_div]
  field_simp

theorem balancedActivation_integral_zero [MeasurableSpace E]
    (μ δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (w : E → ℝ) (hw : Measurable w) (hwi : Integrable w μ) (hc : ∫ e, w e ∂μ = 0) :
    ∫ e, balancedActivation w δ e ∂balancedReferenceLaw μ δ = 0 := by
  have hh := balancedActivation_integral μ δ hδ hδ1 w hw (fun _ => 1) measurable_const
    (by fun_prop)
  grind

theorem boundedIntercept_integrable [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (B) (hB : Measurable B)
    (a b : ℝ) (hb : ∀ e, B e ∈ Icc a b) : Integrable B μ := by
  apply (integrable_const (max |a| |b|)).mono' hB.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro e
  rw [Real.norm_eq_abs]
  grind

theorem boundedIntercept_mean_mem [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (B) (hB : Measurable B)
    (a b : ℝ) (hb : ∀ e, B e ∈ Icc a b) : ∫ e, B e ∂μ ∈ Icc a b := by
  have hBi := boundedIntercept_integrable μ B hB a b hb
  constructor
  · have hh := integral_mono (integrable_const a) hBi fun e => by grind
    simp_all
  · have hh := integral_mono hBi (integrable_const b) fun e => by grind
    simp_all

def finePairPacketReflection (ι M q) : Equiv.Perm (FinePairPacketIndex ι M q) :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) Fin.revPerm) (Equiv.refl _)

section Packet
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

def finePairPacketMarkMass (σ : Measure Z) (a b M q C) (A : Z → ι → ι → ℝ) :=
  signedMarkMass (σ.prod Measure.count) (finePairPacketWeight a b M q C A)

def finePairPacketAbsoluteLaw (σ : Measure Z) (a b : ℝ) (M q) (C : ℝ)
    (A : Z → ι → ι → ℝ) : Measure (Z × FinePairPacketIndex ι M q) :=
  absoluteMarkLaw (σ.prod Measure.count) (finePairPacketWeight a b M q C A)

def finePairPacketActivation (σ : Measure Z) (a b : ℝ) (M q) (C : ℝ)
    (A : Z → ι → ι → ℝ) : Z × FinePairPacketIndex ι M q → ℝ :=
  absoluteActivation (σ.prod Measure.count) (finePairPacketWeight a b M q C A)

def finePairPacketIntercept (a b M q) (e : Z × FinePairPacketIndex ι M q) :=
  (finePairDensityAtom a b M e.2.1).1

def finePairPacketSlope (a b M q) (ψ : Z → ℝ) (e : Z × FinePairPacketIndex ι M q) :=
  densityMargin a b (finePairPacketIntercept a b M q e) / b *
    (finePairDensityAtom a b M e.2.1).2 * ψ e.1

def finePairPacketResponseVector (M q C) (e : Z × FinePairPacketIndex ι M q) :=
  (highResponseMarkAtom C q e.2.2).2

def finePairPacketResponseTime (M q) (e : Z × FinePairPacketIndex ι M q) :=
  (highResponseMarkAtom 0 q e.2.2).1

theorem finePairPacketSlope_joint_measurable [MeasurableSpace U]
    (a b M q) (ψ : Z → U → ℝ)
    (hψ : Measurable fun zu : Z × U => ψ zu.1 zu.2) :
    Measurable fun eu : (Z × FinePairPacketIndex ι M q) × U =>
      finePairPacketSlope a b M q (fun ζ => ψ ζ eu.2) eu.1 := ((measurable_of_countable fun h : FinePairPacketIndex ι M q =>
      densityMargin a b (finePairDensityAtom a b M h.1).1 / b *
        (finePairDensityAtom a b M h.1).2).comp (measurable_snd.comp measurable_fst)).mul (by fun_prop)

theorem finePairPacketIntercept_mem (a b) (hab : a ≤ b) (M q)
    (e : Z × FinePairPacketIndex ι M q) : finePairPacketIntercept a b M q e ∈ Icc a b :=
  exteriorNode_mem a b hab _ e.2.1.1

theorem finePairPacketSlope_bound (a b) (ha : 0 < a) (hab : a < b) (M q ψ) (hψ : ∀ ζ, |ψ ζ| ≤ 1) (e : Z × FinePairPacketIndex ι M q) :
    |finePairPacketSlope a b M q ψ e| ≤ (b - a) / (4 * b) :=
  finePairDensityReset_slope_bound a b ha hab _ _
    (exteriorNode_mem a b hab.le _ e.2.1.1) (fineModulationNode_bound e.2.1.2)
    (fun _ => ψ e.1) () (hψ e.1)

theorem finePairPacketSlope_reflection (a b M q ψ) (ζ : Z)
    (h) :
    finePairPacketSlope a b M q ψ (ζ, finePairPacketReflection ι M q h) =
      -finePairPacketSlope a b M q ψ (ζ, h) := by
  simp [finePairPacketSlope, finePairPacketIntercept, finePairDensityAtom, finePairPacketReflection, (by grind [fineModulationNode] : fineModulationNode h.1.2.rev = -fineModulationNode h.1.2)]

variable (σ : Measure Z) [IsFiniteMeasure σ] (a b : ℝ) (M q : ℕ) (C : ℝ)
  (A : Z → ι → ι → ℝ) (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ)
  (hpos : 0 < finePairPacketMarkMass σ a b M q C A)
include hA hcost hpos

theorem finePairPacketActivation_centered :
    ∫ e, finePairPacketActivation σ a b M q C A e ∂finePairPacketAbsoluteLaw σ a b M q C A = 0 := by
  apply absoluteActivation_centered _ _ (finePairPacketWeight_measurable a b M q C A hA) hpos
  rw [integral_prod _ (finePairPacketWeight_integrable σ a b M q C A hA hcost)]
  have hz ζ : ∑ h : FinePairPacketIndex ι M q, finePairPacketWeight a b M q C A (ζ, h) = 0 := by
    simpa only [finePairPacketObservable, mul_one, responseMatrixAction_zero_mass, mul_zero] using finePairPacketObservable_finite_action a b M q C A (fun _ => 0)
      (fun _ _ _ => 1) (fun _ => 1) ζ
  simp_all

theorem finePairPacketAbsoluteLaw_slope_integral_zero (ha : 0 < a) (hab : a < b)
    (ψ) (hmψ : Measurable ψ) (hψ : ∀ ζ, |ψ ζ| ≤ 1) :
    ∫ e, finePairPacketSlope a b M q ψ e ∂finePairPacketAbsoluteLaw σ a b M q C A = 0 := by
  rw [finePairPacketAbsoluteLaw, absoluteMarkLaw_integral _ _
    (finePairPacketWeight_measurable a b M q C A hA) hpos, integral_prod _ ((finePairPacketWeight_integrable σ a b M q C A hA hcost).abs.mul_bdd
    ((by
      apply measurable_from_prod_countable_left
      unfold finePairPacketSlope finePairPacketIntercept
      measurability : Measurable (finePairPacketSlope (ι := ι) a b M q ψ))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun e => finePairPacketSlope_bound a b ha hab M q ψ hψ e))]
  have finePairPacketSlope_absolute_sum_zero (ζ : Z) : ∑ h : FinePairPacketIndex ι M q, |finePairPacketWeight a b M q C A (ζ, h)| *
    finePairPacketSlope a b M q ψ (ζ, h) = 0 := finite_even_odd_sum_zero _ _ _
      (by have finePairPacketWeight_abs_reflection (h) : |finePairPacketWeight a b M q C A (ζ, finePairPacketReflection ι M q h)| =
            |finePairPacketWeight a b M q C A (ζ, h)| := by simp [finePairPacketWeight, finePairDensityWeight, finePairPacketReflection, (by grind [fineModulationWeight] : |fineModulationWeight h.1.2.rev| = |fineModulationWeight h.1.2|)]
          simp [finePairPacketWeight_abs_reflection])
      (finePairPacketSlope_reflection a b M q ψ ζ)
  simp [finePairPacketSlope_absolute_sum_zero]

end Packet

abbrev standardGaussianLine := gaussianReal 0 1

abbrev standardGaussianPi (d) : Measure (Covariate d) :=
  Measure.pi fun _ => standardGaussianLine

theorem standardGaussian_complex_exp_hasDerivAt (z) :
    HasDerivAt (fun z => Complex.exp (z ^ 2 / 2))
      (z * Complex.exp (z ^ 2 / 2)) z := by
  have hp : HasDerivAt (fun z => z ^ 2 / 2) z z := by
    convert ((hasDerivAt_id z).pow 2).div_const 2 using 1 <;>
      simp <;> ring
  simpa [mul_comm] using hp.cexp

theorem standardGaussian_complex_second_moment (z) :
    ∫ x : ℝ, x ^ 2 * Complex.exp (z * x) ∂standardGaussianLine =
      (1 + z ^ 2) * Complex.exp (z ^ 2 / 2) := by
  have hz : z.re ∈ interior (integrableExpSet id standardGaussianLine) := by
    simp
  have h := hasDerivAt_integral_pow_mul_exp hz 1
  simp at h
  have he := by
    funext z
    have standardGaussian_complex_first_moment : ∫ x : ℝ, x * Complex.exp (z * x) ∂standardGaussianLine =
      z * Complex.exp (z ^ 2 / 2) := by
      have hz : z.re ∈ interior (integrableExpSet id standardGaussianLine) := by
        simp
      have h := hasDerivAt_complexMGF hz
      have he : complexMGF id standardGaussianLine = fun z => Complex.exp (z ^ 2 / 2) := by
        funext z
        simpa [complexMGF] using complexMGF_id_gaussianReal (μ := 0) (v := 1) z
      rw [he] at h
      exact h.unique (standardGaussian_complex_exp_hasDerivAt z)
    exact standardGaussian_complex_first_moment
  rw [he] at h
  have hu := h.unique ((hasDerivAt_id z).mul (standardGaussian_complex_exp_hasDerivAt z))
  grind

def gaussianPhase (w Z : Covariate d) := ∑ l, w l * Z l

def gaussianFourierMomentFactor (p) (t : ℝ) :=
  if p = 0 then 1 else if p = 1 then t * Complex.I else 1 - t ^ 2

theorem standardGaussian_complex_exp (z) :
    ∫ x : ℝ, Complex.exp (z * x) ∂standardGaussianLine = Complex.exp (z ^ 2 / 2) := by
  simpa [complexMGF] using complexMGF_id_gaussianReal (μ := 0) (v := 1) z

theorem standardGaussian_complex_first_moment (z) :
    ∫ x : ℝ, x * Complex.exp (z * x) ∂standardGaussianLine =
      z * Complex.exp (z ^ 2 / 2) := by
  have hz : z.re ∈ interior (integrableExpSet id standardGaussianLine) := by
    simp
  have h := hasDerivAt_complexMGF hz
  have he : complexMGF id standardGaussianLine = fun z => Complex.exp (z ^ 2 / 2) := by
    funext z
    exact standardGaussian_complex_exp z
  rw [he] at h
  exact h.unique (standardGaussian_complex_exp_hasDerivAt z)

theorem standardGaussian_line_fourier_moment (p) (hp : p ≤ 2) (t : ℝ) :
    ∫ x : ℝ, x ^ p * Complex.exp (t * Complex.I * x)
      ∂standardGaussianLine =
      gaussianFourierMomentFactor p t * Complex.exp (-t ^ 2 / 2 : ℝ) := by
  have he : (t * Complex.I) ^ 2 / 2 = (-t ^ 2 / 2 : ℝ) := by
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
  · grind [gaussianFourierMomentFactor, standardGaussian_complex_exp]
  · grind [gaussianFourierMomentFactor, standardGaussian_complex_first_moment]
  · simp only [gaussianFourierMomentFactor, if_neg (by omega : 2 ≠ 0), if_neg (by omega : 2 ≠ 1)]
    rw [standardGaussian_complex_second_moment, he]
    rw [mul_pow, Complex.I_sq]
    ring

theorem gaussian_monomial_characteristic_product (p : Fin d → ℕ)
    (w Z) :
    (∏ l, (Z l : ℂ) ^ p l) * Complex.exp (gaussianPhase w Z * Complex.I) =
      ∏ l, Z l ^ p l * Complex.exp (w l * Complex.I * Z l) := by
  simp only [gaussianPhase, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
    Complex.exp_sum, Finset.prod_mul_distrib]
  congr with l hl
  ring

theorem gaussian_monomial_characteristic_integrable (p : Fin d → ℕ)
    (w) :
    Integrable (fun Z => (∏ l, (Z l : ℂ) ^ p l) *
      Complex.exp (gaussianPhase w Z * Complex.I)) (standardGaussianPi d) := by
  have hi : ∀ l : Fin d, Integrable (fun x : ℝ => x ^ p l *
      Complex.exp (w l * Complex.I * x)) standardGaussianLine := by
    intro l
    exact integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet (by
      simp) _
  convert Integrable.fintype_prod hi using 1
  funext Z
  exact gaussian_monomial_characteristic_product p w Z

def gaussianCrossExponent (a b l : Fin d) :=
  (if l = a then 1 else 0) + if l = b then 1 else 0

theorem gaussianCrossExponent_prod (a b) (Z : Covariate d) :
    ∏ l, (Z l : ℂ) ^ gaussianCrossExponent a b l = Z a * Z b := by
  classical
  have he a : ∏ l, (Z l : ℂ) ^ (if l = a then 1 else 0) = Z a := by
    simp
  simp only [gaussianCrossExponent, pow_add, Finset.prod_mul_distrib, he]

theorem standardGaussian_cross_complex_characteristic (w a b) :
    ∫ Z, Z a * Z b * Complex.exp (gaussianPhase w Z * Complex.I)
      ∂standardGaussianPi d =
      ((if a = b then 1 else 0) - w a * w b) *
        Complex.exp (-(∑ l, w l ^ 2) / 2 : ℝ) := by
  simpa [gaussianCrossExponent_prod, (by
    classical
    by_cases hab : a = b
    · subst b
      have he l : gaussianFourierMomentFactor (gaussianCrossExponent a a l) (w l) =
          if l = a then 1 - (w a : ℂ) ^ 2 else 1 := by
        grind [gaussianCrossExponent, gaussianFourierMomentFactor]
      simp_rw [he]
      rw [Fintype.prod_ite_eq']
      grind
    · have he l : gaussianFourierMomentFactor (gaussianCrossExponent a b l) (w l) =
          (if l = a then w a * Complex.I else 1) *
            if l = b then w b * Complex.I else 1 := by
        grind [gaussianCrossExponent, gaussianFourierMomentFactor]
      simp_rw [he, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
      rw [if_neg hab]
      calc
        _ = w a * w b * Complex.I ^ 2 := by ring
        _ = _ := by simp : ∏ l, gaussianFourierMomentFactor (gaussianCrossExponent a b l) (w l) =
    (if a = b then 1 else 0) - w a * w b)] using (by
    simp_rw [gaussian_monomial_characteristic_product]
    rw [integral_fintype_prod_eq_prod fun l (x : ℝ) =>
      x ^ (gaussianCrossExponent a b) l * Complex.exp (w l * Complex.I * x)]
    have gaussianCrossExponent_le_two (l : Fin d) : gaussianCrossExponent a b l ≤ 2 := by unfold gaussianCrossExponent; grind
    simp_rw [standardGaussian_line_fourier_moment _ ((gaussianCrossExponent_le_two) _) _, Finset.prod_mul_distrib]
    rw [← Complex.exp_sum]
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sum, neg_div]
    rw [Finset.sum_neg_distrib, Finset.sum_div] : ∫ Z, (∏ l, (Z l : ℂ) ^ (gaussianCrossExponent a b) l) * Complex.exp (gaussianPhase w Z * Complex.I)
    ∂standardGaussianPi d =
    (∏ l, gaussianFourierMomentFactor ((gaussianCrossExponent a b) l) (w l)) *
      Complex.exp (-(∑ l, w l ^ 2) / 2 : ℝ))

theorem gaussian_cross_complex_characteristic_integrable (w a b) :
    Integrable (fun Z => Z a * Z b *
      Complex.exp (gaussianPhase w Z * Complex.I)) (standardGaussianPi d) := by
  simpa [gaussianCrossExponent_prod] using
    gaussian_monomial_characteristic_integrable (gaussianCrossExponent a b) w

def gaussianHermite (a b) (Z : Covariate d) :=
  (if a = b then 1 else 0) - Z a * Z b

theorem standardGaussian_cross_integrable (a b) :
    Integrable (fun Z => Z a * Z b) (standardGaussianPi d) := by
  simpa [gaussianPhase] using (gaussian_cross_complex_characteristic_integrable (fun _ => 0) a b).re

theorem standardGaussian_coordinate_square_integral (a) :
    ∫ Z : Covariate d, Z a ^ 2 ∂standardGaussianPi d = 1 := by
  have h := standardGaussian_cross_complex_characteristic (fun _ => 0) a a
  simp [gaussianPhase] at h
  have he : (fun Z => (Z a : ℂ) * Z a) =
      fun Z : Covariate d => ((Z a ^ 2 : ℝ) : ℂ) := by
    simp [pow_two]
  rw [he, integral_complex_ofReal] at h
  simp_all

theorem gaussianHermite_integrable (a b) :
    Integrable (gaussianHermite a b) (standardGaussianPi d) :=
  (integrable_const _).sub (standardGaussian_cross_integrable a b)

/-- Genuine uniform Gaussian coefficient cost: the Hermite amplitude has
L1 norm at most two, independently of the spatial scale and observations. -/
theorem standardGaussian_hermite_abs_integral_le_two (a b) :
    ∫ Z, |gaussianHermite a b Z| ∂standardGaussianPi d ≤ 2 := by
  have ha : Integrable (fun Z => Z a ^ 2) (standardGaussianPi d) := by
    simpa [pow_two] using standardGaussian_cross_integrable a a
  have hb : Integrable (fun Z => Z b ^ 2) (standardGaussianPi d) := by
    simpa [pow_two] using standardGaussian_cross_integrable b b
  have hi : Integrable (fun Z => 1 + (Z a ^ 2 + Z b ^ 2) / 2)
      (standardGaussianPi d) := by fun_prop
  have hab : Integrable (fun Z : Covariate d => Z a ^ 2 + Z b ^ 2)
      _ := ha.add hb
  have hm := integral_mono (gaussianHermite_integrable a b).abs hi fun Z => by
    have hcross : |Z a * Z b| ≤ (Z a ^ 2 + Z b ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|Z a| - |Z b|), sq_abs (Z a), sq_abs (Z b)]
    have hδ : |if a = b then (1 : ℝ) else 0| ≤ 1 := by grind
    exact (abs_sub _ _).trans (by linarith)
  rw [integral_add (integrable_const 1) (hab.div_const 2), integral_div,
    integral_add ha hb, standardGaussian_coordinate_square_integral,
    standardGaussian_coordinate_square_integral] at hm
  norm_num at hm
  linarith

def gaussianSpatialFrequency (lam t : ℝ) (x y : Covariate d) : Covariate d :=
  fun l => Real.sqrt (2 * lam * t) * (y l - x l)

theorem standardGaussian_hermite_cos_integral_const (w a b α β) :
    ∫ Z, gaussianHermite a b Z * α * β * Real.cos (gaussianPhase w Z)
      ∂standardGaussianPi d =
      α * β * (w a * w b) * Real.exp (-(∑ l, w l ^ 2) / 2) := by
  have he : (fun Z => gaussianHermite a b Z * α * β * Real.cos (gaussianPhase w Z)) =
      fun Z => α * β * (gaussianHermite a b Z * Real.cos (gaussianPhase w Z)) := by
    grind
  rw [he, integral_const_mul]
  unfold gaussianHermite
  rw [(by
    have h := congrArg Complex.re ((by
      have hi := gaussian_monomial_characteristic_integrable (fun _ => 0) w
      simp at hi
      simp_rw [sub_mul]
      rw [integral_sub (hi.const_mul _) (gaussian_cross_complex_characteristic_integrable w a b),
        integral_const_mul, (by
          have he : (fun Z => Complex.exp (gaussianPhase w Z * Complex.I)) =
              fun Z => ∏ l, Complex.exp (w l * Z l * Complex.I) := by
            simp [gaussianPhase, Finset.sum_mul, Complex.exp_sum]
          rw [he, integral_fintype_prod_eq_prod fun l (x : ℝ) =>
            Complex.exp (w l * x * Complex.I)]
          have hc l : ∫ x : ℝ, Complex.exp (w l * x * Complex.I)
              ∂standardGaussianLine = Complex.exp (-w l ^ 2 / 2) := by
            rw [← charFun_apply_real, charFun_gaussianReal]
            simp
            ring
          simp_rw [hc]
          rw [← Complex.exp_sum]
          simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat,
            Complex.ofReal_sum, neg_div]
          rw [Finset.sum_neg_distrib, Finset.sum_div] : ∫ Z, Complex.exp (gaussianPhase w Z * Complex.I) ∂standardGaussianPi d =
          Complex.exp (-(∑ l, w l ^ 2) / 2 : ℝ)),
        standardGaussian_cross_complex_characteristic]
      ring : ∫ Z, ((if a = b then 1 else 0) - Z a * Z b) *
      Complex.exp (gaussianPhase w Z * Complex.I) ∂standardGaussianPi d =
      w a * w b * Complex.exp (-(∑ l, w l ^ 2) / 2 : ℝ)))
    have hre := integral_re ((by
      have hi := gaussian_monomial_characteristic_integrable (fun _ => 0) w
      simp at hi
      convert (hi.const_mul (if a = b then 1 else 0)).sub
        (gaussian_cross_complex_characteristic_integrable w a b) using 1
      exact sub_mul _ _ _ : Integrable (fun Z => ((if a = b then 1 else 0) - Z a * Z b) *
      Complex.exp (gaussianPhase w Z * Complex.I)) (standardGaussianPi d)))
    change ∫ Z, (((if a = b then 1 else 0) - Z a * Z b) *
      Complex.exp _).re ∂standardGaussianPi d =
        (∫ Z, ((if a = b then 1 else 0) - Z a * Z b) *
          Complex.exp _ ∂standardGaussianPi d).re at hre
    rw [← hre] at h
    simpa only [Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_add, mul_zero, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_re, apply_ite Complex.re, Complex.one_re, Complex.zero_re, apply_ite Complex.im, Complex.one_im, Complex.zero_im, ite_self] using h : ∫ Z, ((if a = b then 1 else 0) - Z a * Z b) *
    Real.cos (gaussianPhase w Z) ∂standardGaussianPi d =
    w a * w b * Real.exp (-(∑ l, w l ^ 2) / 2))]
  ring

def fairSignValue (b : Fin 2) : ℝ := if b = 0 then 1 else -1

def fairSignLaw : Measure (Fin 2) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 2) • Measure.dirac 1

instance fairSignLaw_probability : IsProbabilityMeasure fairSignLaw := by
  constructor
  simp only [fairSignLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem fairSign_integral (f : Fin 2 → ℝ) :
    ∫ b, f b ∂fairSignLaw = (f 0 + f 1) / 2 := by
  unfold fairSignLaw
  rw [integral_add_measure]
  · norm_num
    ring
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem fairSignValue_abs (b) : |fairSignValue b| = 1 := by
  fin_cases b <;> norm_num [fairSignValue]

theorem fairSignValue_sq (b) : fairSignValue b ^ 2 = 1 := by
  fin_cases b <;> norm_num [fairSignValue]

theorem fairSign_power_moment (k) :
    ∫ b, fairSignValue b ^ k ∂fairSignLaw = if Even k then 1 else 0 := by
  rw [fairSign_integral]
  simp only [fairSignValue]
  by_cases h : Even k
  all_goals simp_all

def cellSignLaw (I) [Fintype I] : Measure (I → Fin 2) :=
  Measure.pi fun _ => fairSignLaw

instance cellSignLaw_probability (I : Type*) [Fintype I] :
    IsProbabilityMeasure (cellSignLaw I) := by
  unfold cellSignLaw
  infer_instance

theorem cellSign_covariance [Fintype I] [DecidableEq I] (i j) :
    ∫ b, fairSignValue (b i) * fairSignValue (b j) ∂cellSignLaw I =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [← pow_two, fairSignValue_sq]
    simp
  · have hi : IndepFun (fun b => b i) (fun b => b j)
        (cellSignLaw I) := (iIndepFun_pi fun _ => measurable_id.aemeasurable).indepFun hij
    rw [hi.integral_fun_comp_mul_comp (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    have cellSign_mean (i) : ∫ b, fairSignValue (b i) ∂cellSignLaw I = 0 := by
      change ∫ b, fairSignValue _ ∂Measure.pi _ = 0
      rw [integral_comp_eval (μ := fun _ => fairSignLaw)
          (by fun_prop)]
      rw [fairSign_integral]
      norm_num [fairSignValue]
    simp [cellSign_mean, hij]

theorem cellSign_product_moment [Fintype I] [Fintype J]
    [DecidableEq I] (p : J → I) :
    ∫ b, ∏ j, fairSignValue (b (p j)) ∂cellSignLaw I =
      if ∀ i, Even (Finset.univ.filter fun j => p j = i).card then 1 else 0 := by
  classical
  have he (b : I → Fin 2) : ∏ j, fairSignValue (b (p j)) =
      ∏ i, fairSignValue (b i) ^ (Finset.univ.filter fun j => p j = i).card := by
    rw [← Finset.prod_fiberwise_of_maps_to' (t := Finset.univ)
       (by simp) fun i => fairSignValue _]
    simp
  simp_rw [he]
  have cellSign_product_power_moment (k : I → ℕ) : ∫ b, ∏ i, fairSignValue (b i) ^ k i ∂cellSignLaw I =
    ∏ i, if Even (k i) then 1 else 0 := by
    change ∫ b, ∏ i, fairSignValue _ ^ k i
      ∂Measure.pi _ = _
    rw [integral_fintype_prod_eq_prod fun i b => fairSignValue b ^ k i]
    simp_rw [fairSign_power_moment]
  rw [cellSign_product_power_moment, Fintype.prod_boole]

theorem measurable_sigma_mk_actual {ι : Type*} {E }
    [∀ i, MeasurableSpace (E i)] (i : ι) : Measurable (Sigma.mk i : E i → Sigma E) := by
  apply Measurable.of_le_map
  exact iInf_le _ i

theorem measurable_sigma_of_fibers {ι : Type*} {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] [MeasurableSpace X]
    (f : Sigma E → X) (hf : ∀ i, Measurable fun e => f ⟨i, e⟩) : Measurable f := by
  change _ ≤ (⨅ i, (inferInstance : MeasurableSpace _).map _).map f
  rw [MeasurableSpace.map_iInf]
  apply le_iInf
  intro i
  exact (hf i).le_map

/-- A countable disjoint union of Borel spaces has precisely the Borel
sigma-algebra of its disjoint-union topology. -/
theorem sigma_borelSpace_actual {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] :
    BorelSpace (Sigma E) := by
  constructor
  apply le_antisymm
  · intro s hs
    have hfiber i :=
      hs.preimage (measurable_sigma_mk_actual i)
    have himage i : MeasurableSet[borel _] (Sigma.mk i '' Sigma.mk i ⁻¹' s) := by
      letI := borel (Sigma E)
      letI : BorelSpace (Sigma E) := ⟨rfl⟩
      exact Topology.IsOpenEmbedding.sigmaMk.measurableEmbedding.measurableSet_image.mpr (hfiber i)
    have he : s = ⋃ i : ι, Sigma.mk i '' Sigma.mk i ⁻¹' s := by
      ext z
      constructor
      · intro hz
        exact mem_iUnion.mpr (by grind)
      · intro hz
        rcases mem_iUnion.mp hz with ⟨i, hi⟩
        rcases hi with ⟨e, he, rfl⟩
        tauto
    exact he ▸ MeasurableSet.iUnion himage
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro i
    exact (hs.preimage continuous_sigmaMk).measurableSet

/-- Standard Borel structure is inherited by the actual disjoint mark
family; the proof supplies a compatible Polish topology. -/
theorem sigma_standardBorel_actual {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] : StandardBorelSpace (Sigma E) := by
  letI := fun i => (upgradeStandardBorel (E i)).toTopologicalSpace
  letI : BorelSpace (Sigma E) := sigma_borelSpace_actual
  infer_instance

section
abbrev partitionFieldFiber (H : Type*) (n) :=
  (Fin n → H) × ((Fin n → Fin 2) → Fin 2)

abbrev partitionFieldMark (H : Type*) := Σ n, partitionFieldFiber H n

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

theorem measurable_variable_finite_eval [MeasurableSpace E]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [MeasurableSpace B]
    (g : E → I → B) (p) (hg : Measurable g) (hp : Measurable p) :
    Measurable fun z => g z (p z) := by
  intro s hs
  have he : (fun z => g z (p z)) ⁻¹' s =
      ⋃ i, p ⁻¹' {i} ∩ (fun z => g z i) ⁻¹' s := by
    ext z
    simp
  measurability

def partitionFieldFiberLaw (μ : Measure H) (n) : Measure (partitionFieldFiber H n) :=
  (Measure.pi fun _ => μ).prod (cellSignLaw _)

instance partitionFieldFiberLaw_probability (μ : Measure H) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (partitionFieldFiberLaw μ n) := by
  unfold partitionFieldFiberLaw
  infer_instance

def poissonCellFieldLaw (μ : Measure H) (r : ℝ≥0) : Measure (partitionFieldMark H) :=
  Measure.sum fun n => ENNReal.ofReal (Real.exp (-r) * r ^ n / n.factorial) •
    (partitionFieldFiberLaw μ n).map (Sigma.mk n)

instance poissonCellFieldLaw_probability (μ : Measure H) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    IsProbabilityMeasure (poissonCellFieldLaw μ r) := by
  constructor
  simp only [poissonCellFieldLaw, Measure.sum_apply _ MeasurableSet.univ,
    Measure.smul_apply, smul_eq_mul]
  have hm n : (partitionFieldFiberLaw μ n).map (Sigma.mk n) Set.univ = 1 := by
    simp
  simp_rw [hm, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg fun n => by positivity
    (hasSum_one_poissonMeasure r).summable, (hasSum_one_poissonMeasure r).tsum_eq]
  simp

instance partitionFieldMark_standardBorel [StandardBorelSpace H] :
    StandardBorelSpace (partitionFieldMark H) := sigma_standardBorel_actual

def partitionFieldPattern (ρ : H → X → Fin 2)
    (h : Fin n → H) (x : X) : Fin n → Fin 2 := fun i => ρ (h i) x

def partitionFieldFiberValue (ρ)
    (z : partitionFieldFiber H n) (x : X) :=
  fairSignValue (z.2 (partitionFieldPattern ρ z.1 x))

def poissonCellFieldValue (ρ)
    (z : partitionFieldMark H) (x : X) := partitionFieldFiberValue ρ z.2 x

theorem partitionFieldFiberValue_abs (ρ)
    (z : partitionFieldFiber H n) (x : X) : |partitionFieldFiberValue ρ z x| = 1 :=
  fairSignValue_abs _

theorem poissonCellFieldValue_abs (ρ)
    (z : partitionFieldMark H) (x : X) : |poissonCellFieldValue ρ z x| = 1 :=
  partitionFieldFiberValue_abs _ _ _

theorem partitionFieldPattern_measurable (ρ)
    (hρ : Measurable (Function.uncurry ρ)) (n) :
    Measurable fun z : (Fin n → H) × X => partitionFieldPattern ρ z.1 z.2 := by
  apply Measurable.of_eval
  intro i
  change Measurable fun z : (Fin n → H) × X => ρ _ z.2
  fun_prop

theorem partitionFieldFiberValue_measurable (ρ)
    (hρ : Measurable (Function.uncurry ρ)) (n) :
    Measurable fun z : partitionFieldFiber H n × X =>
      partitionFieldFiberValue ρ z.1 z.2 := (Measurable.of_discrete : Measurable fairSignValue).comp
    (measurable_variable_finite_eval _ _ measurable_fst.snd ((partitionFieldPattern_measurable ρ hρ n).comp
      (measurable_fst.fst.prodMk measurable_snd)))

theorem partitionFieldFiberValue_measurable_fixed (ρ)
    (hρ : Measurable (Function.uncurry ρ)) (n) (x : X) :
    Measurable fun z : partitionFieldFiber H n => partitionFieldFiberValue ρ z x :=
  (partitionFieldFiberValue_measurable ρ hρ n).comp (measurable_id.prodMk measurable_const)

theorem poissonCellFieldValue_measurable_fixed (ρ)
    (hρ : Measurable (Function.uncurry ρ)) (x : X) :
    Measurable fun z : partitionFieldMark H => poissonCellFieldValue ρ z x := measurable_sigma_of_fibers _ fun n => partitionFieldFiberValue_measurable_fixed ρ hρ n x

theorem poissonCellField_integral_series (μ) [IsProbabilityMeasure μ]
    (r) (f : partitionFieldMark H → ℝ) (hf : Measurable f)
    (hfbound : ∀ z, |f z| ≤ 1) :
    ∫ z, f z ∂poissonCellFieldLaw μ r =
      ∑' n, Real.exp (-r) * r ^ n / n.factorial *
        ∫ z, f ⟨n, z⟩ ∂partitionFieldFiberLaw μ n := by
  have hi : Integrable f (poissonCellFieldLaw μ r) :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun z => by simp_all))
  rw [poissonCellFieldLaw, integral_sum_measure hi]
  congr with n
  rw [integral_smul_measure, integral_map (measurable_sigma_mk_actual n).aemeasurable
    hf.aestronglyMeasurable]
  have hw : 0 ≤ Real.exp (-r) * r ^ n / n.factorial := by positivity
  simp_all

def partitionSameProbability (μ : Measure H) (ρ : H → X → Fin 2) (x y) :=
  ∫ h, if ρ h x = ρ h y then (1 : ℝ) else 0 ∂μ

theorem poisson_weighted_power_hasSum (r : ℝ≥0) (p) :
    HasSum (fun n => Real.exp (-r) * r ^ n / n.factorial * p ^ n)
      (Real.exp (-r * (1 - p))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp (r * p)).mul_left
    (Real.exp (-r)) using 1
  · ext n
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    ring

theorem poissonCellField_covariance (μ) [IsProbabilityMeasure μ]
    (r) (ρ : H → X → Fin 2) (hρ : Measurable (Function.uncurry ρ)) (x y) :
    ∫ z, poissonCellFieldValue ρ z x * poissonCellFieldValue ρ z y
      ∂poissonCellFieldLaw μ r =
        Real.exp (-r * (1 - partitionSameProbability μ ρ x y)) := by
  rw [poissonCellField_integral_series μ r (fun z =>
    poissonCellFieldValue ρ z x * poissonCellFieldValue ρ z y)
    ((poissonCellFieldValue_measurable_fixed ρ hρ x).mul
      (poissonCellFieldValue_measurable_fixed ρ hρ y))
    (by simp [poissonCellFieldValue_abs])]
  have partitionFieldFiber_covariance (n x y) : ∫ z, partitionFieldFiberValue ρ z x * partitionFieldFiberValue ρ z y
    ∂partitionFieldFiberLaw μ n = partitionSameProbability μ ρ x y ^ n := by
    have hm :=
      (partitionFieldFiberValue_measurable_fixed ρ hρ n x).mul
        (partitionFieldFiberValue_measurable_fixed ρ hρ n y)
    have hi : Integrable (fun z : partitionFieldFiber H n =>
        partitionFieldFiberValue ρ z x * partitionFieldFiberValue ρ z y)
        (partitionFieldFiberLaw μ n) := Integrable.of_bound hm.aestronglyMeasurable 1
          (by simp [partitionFieldFiberValue_abs])
    rw [partitionFieldFiberLaw, integral_prod _ hi]
    simp [partitionFieldFiberValue, cellSign_covariance]
    have he h :
        (if partitionFieldPattern ρ h x = partitionFieldPattern ρ h y then 1 else 0) =
          ∏ i : Fin n, if ρ (h i) x = ρ (h i) y then (1 : ℝ) else 0 := by
      rw [Fintype.prod_boole]
      simp only [partitionFieldPattern, funext_iff]
      simp
    simp_rw [he]
    rw [integral_fintype_prod_eq_pow fun h => if ρ h x = ρ h y then 1 else 0]
    simp [partitionSameProbability]
  simp only [poissonCellFieldValue, partitionFieldFiber_covariance]
  exact (poisson_weighted_power_hasSum r _).tsum_eq
end

def hyperplaneRadius (Z : Covariate d) := ∑ r, |Z r|

def hyperplaneCube (d) : Set (Covariate d) := {u | ∀ r, |u r| ≤ 1}

def hyperplaneSlab (d) : Set (Covariate d × ℝ) :=
  {h | |h.2| ≤ hyperplaneRadius h.1}

def gaussianHyperplaneIntensity (d) : Measure (Covariate d × ℝ) :=
  ((standardGaussianPi d).prod volume).restrict (hyperplaneSlab d)

def hyperplaneHalfspace (h : Covariate d × ℝ) (u : Covariate d) : Fin 2 :=
  if gaussianPhase u h.1 ≤ h.2 then 0 else 1

theorem hyperplaneRadius_nonneg (Z : Covariate d) : 0 ≤ hyperplaneRadius Z :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem hyperplaneRadius_continuous : Continuous (hyperplaneRadius (d := d)) := by
  unfold hyperplaneRadius
  fun_prop

theorem hyperplaneHalfspace_measurable :
    Measurable (Function.uncurry (hyperplaneHalfspace (d := d))) := by
  have hp : Measurable fun z : (Covariate d × ℝ) × Covariate d =>
      gaussianPhase z.2 z.1.1 := by
    unfold gaussianPhase
    fun_prop
  exact Measurable.ite (by measurability) measurable_const measurable_const

theorem hyperplane_phase_bound (Z u) (hu : u ∈ hyperplaneCube d) :
    |gaussianPhase u Z| ≤ hyperplaneRadius Z := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r _
  simpa using mul_le_mul_of_nonneg_right (hu r) (abs_nonneg (Z r))

def hyperplaneSeparationSet (u v : Covariate d) :=
  {h | hyperplaneHalfspace h u ≠ hyperplaneHalfspace h v}

theorem hyperplaneSeparationSet_measurable (u v : Covariate d) :
    MeasurableSet (hyperplaneSeparationSet u v) := (measurableSet_eq_fun
    (hyperplaneHalfspace_measurable.comp (measurable_id.prodMk measurable_const))
    (hyperplaneHalfspace_measurable.comp (measurable_id.prodMk measurable_const))).compl

theorem hyperplane_separation_slice (Z u v : Covariate d) :
    (fun b => (Z, b)) ⁻¹' hyperplaneSeparationSet u v =
      Ico (min (gaussianPhase u Z) (gaussianPhase v Z))
        (max (gaussianPhase u Z) (gaussianPhase v Z)) := by
  grind [hyperplaneSeparationSet, hyperplaneHalfspace]

theorem hyperplane_slab_slice (Z) :
    (fun b => (Z, b)) ⁻¹' hyperplaneSlab d =
      Icc (-hyperplaneRadius Z) (hyperplaneRadius Z) := by
  grind [hyperplaneSlab]

theorem hyperplane_coordinate_integrable (r) :
    Integrable (fun Z => Z r) (standardGaussianPi d) := integrable_comp_eval (f := id)
    ((memLp_id_gaussianReal 1).integrable (by norm_num))

def hyperplaneNormalizingConstant (d) :=
  ∫ Z, 2 * hyperplaneRadius Z ∂standardGaussianPi d

theorem hyperplaneNormalizingConstant_eq (d) :
    hyperplaneNormalizingConstant d =
      2 * d * ∫ z : ℝ, |z| ∂standardGaussianLine := by
  rw [hyperplaneNormalizingConstant, integral_const_mul]
  unfold hyperplaneRadius
  rw [integral_finsetSum _ fun r _ => (hyperplane_coordinate_integrable r).abs]
  have hi r : ∫ Z : Covariate d, |Z r| ∂standardGaussianPi d =
      ∫ z : ℝ, |z| ∂standardGaussianLine := integral_comp_eval (μ := fun _ => standardGaussianLine)
        (by fun_prop)
  simp_rw [hi]
  simp
  ring

theorem gaussianHyperplaneIntensity_univ_ofReal (d) :
    gaussianHyperplaneIntensity d univ = ENNReal.ofReal (hyperplaneNormalizingConstant d) := by
  rw [(by
    have hyperplaneSlab_measurable : MeasurableSet (hyperplaneSlab d) := measurableSet_le measurable_snd.abs (hyperplaneRadius_continuous.measurable.comp measurable_fst)
    rw [gaussianHyperplaneIntensity, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Measure.prod_apply (hyperplaneSlab_measurable)]
    simp_rw [hyperplane_slab_slice, Real.volume_Icc]
    ring : gaussianHyperplaneIntensity d univ =
    ∫⁻ Z, ENNReal.ofReal (2 * hyperplaneRadius Z) ∂standardGaussianPi d)]
  have hyperplaneRadius_integrable : Integrable hyperplaneRadius (standardGaussianPi d) := integrable_finsetSum _ fun r _ => (hyperplane_coordinate_integrable r).abs
  exact (ofReal_integral_eq_lintegral_ofReal ((hyperplaneRadius_integrable).const_mul 2)
    (Filter.Eventually.of_forall (by simp [hyperplaneRadius_nonneg]))).symm

theorem hyperplanePhase_integrable (u) :
    Integrable (gaussianPhase u) (standardGaussianPi d) := integrable_finsetSum _ fun r _ => (hyperplane_coordinate_integrable r).const_mul _

theorem gaussianHyperplaneIntensity_separation_ofReal (u v)
    (hu : u ∈ hyperplaneCube d) (hv : v ∈ hyperplaneCube d) :
    gaussianHyperplaneIntensity d (hyperplaneSeparationSet u v) =
      ENNReal.ofReal (∫ Z, |gaussianPhase u Z - gaussianPhase v Z| ∂standardGaussianPi d) := (by
        rw [gaussianHyperplaneIntensity, Measure.restrict_apply
          (hyperplaneSeparationSet_measurable u v),
          inter_eq_left.mpr ((by
            intro h hh
            have hs := (Set.ext_iff.mp (hyperplane_separation_slice h.1 u v) h.2).mp hh
            have hu' := abs_le.mp (hyperplane_phase_bound h.1 u hu)
            have hv' := abs_le.mp (hyperplane_phase_bound h.1 v hv)
            exact abs_le.mpr ⟨by grind,
              hs.2.le.trans (by grind)⟩)),
          Measure.prod_apply (hyperplaneSeparationSet_measurable u v)]
        have hyperplane_separation_slice_volume (Z : Covariate d) : volume ((fun b => (Z, b)) ⁻¹' hyperplaneSeparationSet u v) =
          ENNReal.ofReal |gaussianPhase u Z - gaussianPhase v Z| := by rw [hyperplane_separation_slice, Real.volume_Ico, max_sub_min_eq_abs, abs_sub_comm]
        simp_rw [hyperplane_separation_slice_volume] : gaussianHyperplaneIntensity d (hyperplaneSeparationSet u v) =
        ∫⁻ Z, ENNReal.ofReal |gaussianPhase u Z - gaussianPhase v Z| ∂standardGaussianPi d) ▸ (ofReal_integral_eq_lintegral_ofReal
    ((hyperplanePhase_integrable u).sub (hyperplanePhase_integrable v)).abs
    (Filter.Eventually.of_forall (by simp))).symm

def gaussianAbsoluteMean := ∫ z : ℝ, |z| ∂standardGaussianLine

theorem gaussianAbsoluteMean_pos : 0 < gaussianAbsoluteMean := by
  have hn : 0 ≤ gaussianAbsoluteMean := integral_nonneg fun _ => abs_nonneg _
  by_contra h
  have hz : gaussianAbsoluteMean = 0 := by linarith
  have hid : id =ᵐ[standardGaussianLine] fun _ => 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => abs_nonneg z) (IsGaussian.integrable_id (μ := standardGaussianLine).norm)).mp hz] with z hz
    simp_all
  have hv := variance_congr hid
  rw [variance_id_gaussianReal] at hv
  change 1 = Var[0; standardGaussianLine] at hv
  simp_all

theorem euclideanNorm_eq_toLp_norm (v : Covariate d) :
    euclideanNorm v = ‖WithLp.toLp 2 v‖ := by
  simp [euclideanNorm, EuclideanSpace.norm_eq]

theorem gaussianPhase_abs_integral (v) :
    ∫ Z, |gaussianPhase v Z| ∂standardGaussianPi d =
      gaussianAbsoluteMean * euclideanNorm v := by
  have hphase : Measurable (gaussianPhase v) := by unfold gaussianPhase; fun_prop
  rw [← integral_map hphase.aemeasurable (by fun_prop), (by
    let L := innerSL ℝ (WithLp.toLp 2 v)
    have hfun : gaussianPhase v = L ∘ WithLp.toLp 2 := by
      funext Z
      have gaussianPhase_eq_inner : gaussianPhase v Z = inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 Z) := by simp [gaussianPhase, PiLp.inner_apply, mul_comm]
      exact gaussianPhase_eq_inner
    rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
      map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal L,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian, gaussianReal_map_const_mul]
    simp
    congr 1
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    simp only [L, innerSL_apply_norm, ← euclideanNorm_eq_toLp_norm]
    rfl : (standardGaussianPi d).map (gaussianPhase v) =
    standardGaussianLine.map fun z => euclideanNorm v * z),
    integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (show 0 ≤ euclideanNorm v by unfold euclideanNorm; positivity)]
  rw [integral_const_mul]
  exact mul_comm _ _

theorem even_cells_two_disjoint_pairs {I J : Type*} [DecidableEq I] [DecidableEq J]
    (s : Finset J) (p : J → I) (hs : 4 ≤ s.card)
    (h : ∀ i, Even (s.filter fun j => p j = i).card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ e ∈ s,
      b ≠ a ∧ c ≠ a ∧ c ≠ b ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧
        p b = p a ∧ p e = p c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have even_cell_has_partner (s : Finset J) (h : ∀ i, Even (s.filter fun j => p j = i).card) (a) (ha : a ∈ s) : ∃ b ∈ s, b ≠ a ∧ p b = p a := by
    let f := s.filter fun j => p j = p a
    have he : Even f.card := by tauto
    have hne : 0 < (f.erase a).card := by
      grind
    grind
  obtain ⟨b, hb, hab, hpab⟩ := even_cell_has_partner s h a ha
  let t := (s.erase a).erase b
  have ht : 2 ≤ t.card := by
    grind
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  have heven : ∀ i, Even (((s.erase a).erase b).filter fun j => p j = i).card := by
    intro i
    rw [Finset.filter_erase, Finset.filter_erase]
    by_cases hpa : p a = i
    · have k := h i
      grind
    simp_all
  have e := even_cell_has_partner t heven c hc
  grind

section
variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

theorem partitionFieldFiber_product_moment (μ) [IsProbabilityMeasure μ]
    (ρ : H → X → Fin 2) (hρ : Measurable (Function.uncurry ρ)) (n j)
    (U : Fin j → X) :
    ∫ z, ∏ l, partitionFieldFiberValue ρ z (U l) ∂partitionFieldFiberLaw μ n =
      ∫ h, if ∀ p,
        Even (Finset.univ.filter fun l => partitionFieldPattern ρ h (U l) = p).card
        then 1 else 0 ∂Measure.pi fun _ : Fin n => μ := by
  rw [partitionFieldFiberLaw, integral_prod _
    ((by
      apply Integrable.of_bound
        (Finset.measurable_prod _ fun l _ =>
          partitionFieldFiberValue_measurable_fixed ρ hρ n _).aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun z => by
        simp [partitionFieldFiberValue_abs]))]
  simp [partitionFieldFiberValue, cellSign_product_moment]

end

section
variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

def pairSameIndicator (ρ : H → X → Fin 2) (x y : X) (h : H) : ℝ :=
  if ρ h x = ρ h y then 1 else 0

theorem pairSameIndicator_measurable (ρ : H → X → Fin 2)
    (hρ : Measurable (Function.uncurry ρ)) (x y) :
    Measurable (pairSameIndicator ρ x y) := by
  apply Measurable.ite
  all_goals measurability

def partitionBothProbability (μ : Measure H) (ρ) (a b c e : X) :=
  ∫ h, pairSameIndicator ρ a b h * pairSameIndicator ρ c e h ∂μ

def partitionFiberBothIndicator (ρ : H → X → Fin 2) (n)
    (a b c e : X) (h : Fin n → H) : ℝ :=
  if partitionFieldPattern ρ h a = partitionFieldPattern ρ h b ∧
    partitionFieldPattern ρ h c = partitionFieldPattern ρ h e then 1 else 0

def poissonCellBothIndicator (ρ) (a b c e : X)
    (z : partitionFieldMark H) := partitionFiberBothIndicator ρ z.1 a b c e z.2.1

theorem poissonCellBothIndicator_measurable (ρ : H → X → Fin 2)
    (hρ : Measurable (Function.uncurry ρ)) (a b c e) :
    Measurable (poissonCellBothIndicator ρ a b c e) :=
  measurable_sigma_of_fibers _ fun n =>
    ((by
      apply Measurable.ite
      · apply MeasurableSet.inter
        · exact measurableSet_eq_fun
            ((partitionFieldPattern_measurable ρ hρ n).comp
              (measurable_id.prodMk measurable_const))
            ((partitionFieldPattern_measurable ρ hρ n).comp
              (measurable_id.prodMk measurable_const))
        · exact measurableSet_eq_fun
            ((partitionFieldPattern_measurable ρ hρ n).comp
              (measurable_id.prodMk measurable_const))
            ((partitionFieldPattern_measurable ρ hρ n).comp
              (measurable_id.prodMk measurable_const))
      all_goals fun_prop : Measurable (partitionFiberBothIndicator ρ n a b c e))).comp measurable_fst

theorem poissonCellBothIndicator_integral (μ) [IsProbabilityMeasure μ]
    (r) (ρ : H → X → Fin 2) (hρ : Measurable (Function.uncurry ρ)) (a b c e) :
    ∫ z, poissonCellBothIndicator ρ a b c e z ∂poissonCellFieldLaw μ r =
      Real.exp (-r * (1 - partitionBothProbability μ ρ a b c e)) := by
  rw [poissonCellField_integral_series μ r _
    (poissonCellBothIndicator_measurable ρ hρ a b c e)
    (by grind [poissonCellBothIndicator, partitionFiberBothIndicator])]
  have hf n : ∫ z : partitionFieldFiber H n,
      poissonCellBothIndicator ρ a b c e ⟨n, z⟩ ∂partitionFieldFiberLaw μ n =
      partitionBothProbability μ ρ a b c e ^ n := by
    change ∫ z : (Fin n → H) × ((Fin n → Fin 2) → Fin 2),
      partitionFiberBothIndicator ρ n a b c e z.1
      ∂(Measure.pi _).prod _ = _
    rw [integral_fun_fst]
    simp [(by
      have he h : partitionFiberBothIndicator ρ n a b c e h =
          ∏ i : Fin n, pairSameIndicator ρ a b (h i) * pairSameIndicator ρ c e (h i) := by
        have hh z : pairSameIndicator ρ a b z * pairSameIndicator ρ c e z =
            if ρ z a = ρ z b ∧ ρ z c = ρ z e then 1 else 0 := by
          unfold pairSameIndicator
          grind
        simp_rw [hh]
        unfold partitionFiberBothIndicator
        rw [Fintype.prod_boole]
        simp [partitionFieldPattern, funext_iff, forall_and]
      simp_rw [he]
      rw [integral_fintype_prod_eq_pow
        fun h => pairSameIndicator ρ a b h * pairSameIndicator ρ c e h]
      simp [partitionBothProbability] : ∫ h, partitionFiberBothIndicator ρ n a b c e h
      ∂Measure.pi (fun _ : Fin n => μ) = partitionBothProbability μ ρ a b c e ^ n)]
  simp_rw [hf]
  exact (poisson_weighted_power_hasSum r _).tsum_eq
end

end NearlyMinimax
