module

public import NearlyMinimax.HighResponseUpdates

@[expose] public section

noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! High-order remainder of the actual finite response reset.  The
derivative budget below is derived from the ternary factors. -/

open Polynomial

/-- Leibniz and the binomial theorem give a count-power derivative bound
for a genuine finite product, without an exponential in the count. -/
theorem polynomial_product_iterate_derivative_abs_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → ℝ[X]) {b z : ℝ} (hb : 0 ≤ b)
    (hP : ∀ i ∈ s, ∀ r : ℕ, |(derivative^[r] (P i)).eval z| ≤ b ^ r) :
    ∀ r : ℕ, |(derivative^[r] (∏ i ∈ s, P i)).eval z| ≤ ((s.card : ℝ) * b) ^ r := by
  induction s using Finset.induction_on with
  | empty =>
    intro r
    by_cases hr : r = 0
    · simp [hr]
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
        simp only [nsmul_eq_mul, eval_mul, eval_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ r.choose k)]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul (hP i (Finset.mem_insert_self _ _) (r - k))
          (ih (fun j hj => hP j (Finset.mem_insert_of_mem hj)) k)
          (abs_nonneg _) (pow_nonneg hb _)
      _ = (((s.card : ℝ) * b) + b) ^ r := by
        rw [add_pow]
        grind
      _ = _ := by
        rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        ring

section
variable {P : ℝ[X]} {r : ℕ}

theorem polynomial_iteratedDerivWithin_eval {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin r (fun z => P.eval z) (Icc (0 : ℝ) 1) z =
      (derivative^[r] P).eval z := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))]
  · exact congrFun (show iteratedDeriv r (fun z => P.eval z) = fun z => (derivative^[r] P).eval z by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
        funext z
        simp) z
  · simpa only [coe_aeval_eq_eval] using
      (P.contDiff_aeval (𝕜 := ℝ) r).contDiffAt
  · exact hz

end

section
variable (a f V δ η ρ : ℝ) (q : ℕ) (hq : 1 ≤ q) (P : ℝ[X]) {B z : ℝ} (y : Fin 3)

/-- Coefficient truncation is exactly the analytic Taylor polynomial at
zero, including its one-sided endpoint derivatives. -/
def polynomialResponseTaylor : ℝ[X] :=
  ∑ k ∈ Finset.range (2 * q + 2), monomial k (P.coeff k)

theorem polynomial_response_taylor_eval :
    (polynomialResponseTaylor q P).eval z =
      taylorWithinEval (fun z => P.eval z) (2 * q + 1) (Icc (0 : ℝ) 1) 0 z := by
  rw [taylor_within_apply]
  simp only [polynomialResponseTaylor, eval_finsetSum, eval_monomial]
  apply Finset.sum_congr rfl
  intro k hk
  rw [polynomial_iteratedDerivWithin_eval (by norm_num), ← coeff_zero_eq_eval_zero,
    coeff_iterate_derivative]
  simp only [Nat.zero_add, Nat.descFactorial_self, nsmul_eq_mul, sub_zero, smul_eq_mul]
  field_simp

include hq

/-- The fixed extraction defect follows from an actual derivative bound
and Taylor's theorem, with exact extraction of every lower-order term. -/
theorem polynomial_response_extraction_remainder
    (hB : 0 ≤ B)
    (hderiv : ∀ z ∈ Icc (0 : ℝ) 1,
      |(derivative^[2 * q + 2] P).eval z| ≤ B) :
    |(∑ j : Fin (2 * q + 2), responseWeight j * P.eval (responseNode q j)) -
      P.coeff 2| ≤ (∑ j : Fin (2 * q + 2), |responseWeight j|) * B := by
  have polynomial_response_taylor_exact :
      (∑ j : Fin (2 * q + 2), responseWeight j *
        (polynomialResponseTaylor q P).eval (responseNode q j)) = P.coeff 2 := by
    have hdeg : (polynomialResponseTaylor q P).natDegree ≤ 2 * q + 1 := by
      apply natDegree_sum_le_of_forall_le
      intro k hk
      exact (natDegree_monomial_le _).trans (by grind)
    rw [response_rule_exact _
      (degree_le_natDegree.trans_lt (by exact_mod_cast
        (show (polynomialResponseTaylor q P).natDegree < 2 * q + 2 from hdeg.trans_lt (by omega))))]
    simp only [polynomialResponseTaylor, finsetSum_coeff, coeff_monomial]
    simp [Finset.mem_range, show 2 < 2 * q + 2 by omega]
  rw [← polynomial_response_taylor_exact, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j : Fin (2 * q + 2), |responseWeight j| * B := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← mul_sub, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [polynomial_response_taylor_eval]
      have hsmooth : ContDiff ℝ (2 * q + 1 + 1) (fun z => P.eval z) := by
        simpa only [coe_aeval_eq_eval] using P.contDiff_aeval (𝕜 := ℝ) (2 * q + 1 + 1)
      have h := taylor_mean_remainder_bound (f := fun z => P.eval z) (n := 2 * q + 1)
        (by norm_num : (0 : ℝ) ≤ 1) hsmooth.contDiffOn (responseNode_mem_unit q j)
        (fun z hz => by
          rw [polynomial_iteratedDerivWithin_eval hz]
          simpa only [Real.norm_eq_abs, show 2 * q + 1 + 1 = 2 * q + 2 by omega] using hderiv z hz)
      rw [Real.norm_eq_abs, sub_zero] at h
      apply h.trans
      have hz := responseNode_mem_unit q j
      have hpow : (responseNode q j) ^ (2 * q + 1 + 1) ≤ 1 :=
        pow_le_one₀ hz.1 hz.2
      apply (div_le_self (mul_nonneg hB (pow_nonneg hz.1 _)) (by
          exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos (2 * q + 1))))).trans
      nlinarith
    _ = _ := by rw [Finset.sum_mul]

omit hq

/-- First and second formal line derivatives are the actual ternary
derivatives; all subsequent ones vanish. -/
theorem ternary_line_derivative_eval :
    (ternaryLinePolynomial a f V δ y).derivative.eval z =
      δ * ternaryMeanDerivative a (f + z * δ) y := by
  have h := (ternary_hasDerivAt_mean a (f + z * δ) V y).comp z
    (((hasDerivAt_id z).mul_const δ).const_add f)
  have he := (ternaryLinePolynomial a f V δ y).hasDerivAt z
  simp only [ternary_line_polynomial_eval] at he
  exact he.unique (h.congr_deriv (by ring))

theorem ternary_line_second_derivative_eval :
    (ternaryLinePolynomial a f V δ y).derivative.derivative.eval z =
      δ ^ 2 * ternaryMeanSecondDerivative a y := by
  have h := ((ternary_hasDerivAt_mean_derivative a (f + z * δ) y).comp z
    (((hasDerivAt_id z).mul_const δ).const_add f)).const_mul δ
  have he := (ternaryLinePolynomial a f V δ y).derivative.hasDerivAt z
  simp only [ternary_line_derivative_eval] at he
  exact he.unique (h.congr_deriv (by ring))

include hq

/-- The scalar response error at every count has the true fixed high
power of the signal amplitude, with a count-polynomial prefactor. -/
theorem response_scalar_high_order_remainder {n : ℕ}
    {a V η ρ B : ℝ} {f δ : Fin n → ℝ} {y : Fin n → Fin 3}
    (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hMean : (2 * ρ + a) / a ^ 2 ≤ B) (hSecond : 2 / a ^ 2 ≤ B)
    (hf : ∀ z ∈ Icc (0 : ℝ) 1, ∀ i, |f i + z * δ i| ≤ ρ)
    (hp : ∀ z ∈ Icc (0 : ℝ) 1, ∀ i u, 0 ≤ ternaryMass a (f i + z * δ i) V u)
    (hδ : ∀ i, |δ i| ≤ 2 * η) :
    |(∑ j : Fin (2 * q + 2), responseWeight j *
      ∏ i, ternaryMass a (f i + responseNode q j * δ i) V (y i)) -
      (responseLinePolynomial a V f δ y).coeff 2| ≤
      (∑ j : Fin (2 * q + 2), |responseWeight j|) *
        ((n : ℝ) * (2 * η * B)) ^ (2 * q + 2) := by
  simp only [← response_line_polynomial_eval]
  apply polynomial_response_extraction_remainder q hq _ (by positivity)
  intro z hz
  simpa only [responseLinePolynomial, Finset.card_univ, Fintype.card_fin] using
    polynomial_product_iterate_derivative_abs_bound Finset.univ
      (fun i : Fin n => ternaryLinePolynomial a (f i) V (δ i) (y i)) (by positivity)
      (fun i _ => by
        let δ := δ i
        let y := y i
        have hp := hp z hz i
        intro r
        rcases r with _ | _ | _ | r
        · rw [Function.iterate_zero_apply, ternary_line_polynomial_eval, pow_zero,
            abs_of_nonneg (hp y)]
          exact ternary_mass_le_one ha.ne' hp
        · rw [Function.iterate_one, ternary_line_derivative_eval, pow_one, abs_mul]
          apply (mul_le_mul (hδ i) ((ternary_mean_derivative_abs_bound ha hρ (hf z hz i)).trans hMean)
            (abs_nonneg _) (by positivity : 0 ≤ 2 * η)).trans_eq
          ring
        · change |(derivative^[2] (ternaryLinePolynomial a (f i) V δ y)).eval z| ≤ (2 * η * B) ^ 2
          rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply', Function.iterate_one,
            ternary_line_second_derivative_eval, abs_mul, abs_of_nonneg (sq_nonneg δ)]
          have hSB : 2 / a ^ 2 ≤ B ^ 2 := hSecond.trans (by nlinarith)
          refine (mul_le_mul ?_ ((ternary_mean_second_derivative_abs_bound ha).trans hSB)
            (abs_nonneg _) (by positivity : 0 ≤ (2 * η) ^ 2)).trans_eq (by ring)
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hδ i) 2
        · rw [iterate_derivative_eq_zero ((ternary_line_polynomial_natDegree a (f i) V δ y).trans_lt
            (by omega)), eval_zero, abs_zero]
          positivity) (2 * q + 2)

end

section SpatialRemainder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable {n : ℕ} (C a V η : ℝ) (A : ι → ι → ℝ) (hC : C ≠ 0) (hA : ∀ i j, A i j = A j i)
  (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ) (y : Fin n → Fin 3)

/-- The genuine Hessian contraction, represented by its polynomial
quadratic coefficient. -/
def highResponseQuadraticAction : ℝ :=
  covarianceAction C A (fun v =>
    (responseLinePolynomial a V (coefficientRegression η g w φ c)
      (coefficientDirection η w φ c v) y).coeff 2)

theorem high_response_quadratic_eq_exact_rule :
    highResponseQuadraticAction C a V η A g w φ c y =
      responseMatrixAction n C A c (fun c => highResponseProduct a V η g w φ c y) := by
  unfold highResponseQuadraticAction responseMatrixAction
  apply congrArg (covarianceAction C A)
  funext v
  simp only [highResponseProduct, coefficientRegression_reset]
  exact (response_line_rule_exact a V _ _ y le_rfl).symm

include hC hA

end

omit [DecidableEq ι] in
theorem coefficient_direction_abs_le {n : ℕ} {C η : ℝ} (hη : 0 ≤ η)
    {w : Fin n → ℝ} {φ : Fin n → ι → ℝ} {c v : ι → ℝ}
    (hc : ∑ k, |c k| ≤ C⁻¹) (hv : ∑ k, |v k| ≤ C⁻¹)
    (hw : ∀ i, |w i| ≤ 1)
    (hφ : ∀ v : ι → ℝ, (∑ k, |v k|) ≤ C⁻¹ → ∀ i, |∑ k, φ i k * v k| ≤ 1)
    {i : Fin n} : |coefficientDirection η w φ c v i| ≤ 2 * η := by
  have hprof : |∑ k, φ i k * (v k - c k)| ≤ 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact (abs_sub _ _).trans (by linarith [hφ v hv i, hφ c hc i])
  change |η * w i * (∑ k, φ i k * (v k - c k))| ≤ 2 * η
  rw [abs_mul]
  refine (mul_le_mul ?_ hprof (abs_nonneg _) hη).trans_eq (by ring)
  rw [abs_mul, abs_of_nonneg hη]
  bound

omit [DecidableEq ι] in
theorem coefficient_regression_reset_abs_le {n : ℕ} {C η ρ : ℝ}
    (hη : 0 ≤ η) (hηρ : η ≤ ρ / 2) {g w : Fin n → ℝ}
    {φ : Fin n → ι → ℝ} {c v : ι → ℝ} {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (hc : ∑ k, |c k| ≤ C⁻¹) (hv : ∑ k, |v k| ≤ C⁻¹)
    (hg : ∀ i, |g i| ≤ ρ / 2) (hw : ∀ i, |w i| ≤ 1)
    (hφ : ∀ v : ι → ℝ, (∑ k, |v k|) ≤ C⁻¹ → ∀ i, |∑ k, φ i k * v k| ≤ 1)
    {i : Fin n} :
    |coefficientRegression η g w φ c i + z * coefficientDirection η w φ c v i| ≤ ρ := by
  rw [← congrFun (coefficientRegression_reset) i]
  have hprof := hφ _ (coefficientReset_mem_ball z hz hc hv) i
  change |g i + η * w i * (∑ k, φ i k * coefficientReset c v z k)| ≤ ρ
  have hpterm : |η * w i * (∑ k, φ i k * coefficientReset c v z k)| ≤ η := by
    rw [abs_mul]
    refine (mul_le_mul ?_ hprof (abs_nonneg _) hη).trans_eq (mul_one η)
    rw [abs_mul, abs_of_nonneg hη]
    exact (mul_le_mul_of_nonneg_left (hw i) hη).trans_eq (mul_one η)
  grind

variable {n : ℕ} (q : ℕ) (hq : 1 ≤ q) (C a V η ρ B : ℝ) (hC : 0 < C) (ha : 0 < a)
  (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ / 2) (hB : 1 ≤ B)
  (hMean : (2 * ρ + a) / a ^ 2 ≤ B) (hSecond : 2 / a ^ 2 ≤ B) (A : ι → ι → ℝ)
  (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ) (y : Fin n → Fin 3)
  (hc : ∑ k, |c k| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ / 2) (hw : ∀ i, |w i| ≤ 1)
  (hφ : ∀ v : ι → ℝ, (∑ k, |v k|) ≤ C⁻¹ → ∀ i, |∑ k, φ i k * v k| ≤ 1)
  (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ u, 0 ≤ ternaryMass a f V u)

/-- A fixed budget determined only by the ternary neighborhood. -/
def highResponseDerivativeBudget : ℝ :=
  max 1 (max ((2 * ρ + a) / a ^ 2) (2 / a ^ 2))

theorem highResponseDerivativeBudget_guards :
    1 ≤ highResponseDerivativeBudget a ρ ∧
    (2 * ρ + a) / a ^ 2 ≤ highResponseDerivativeBudget a ρ ∧
    2 / a ^ 2 ≤ highResponseDerivativeBudget a ρ := ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- The actual response Taylor defect. -/
def highResponseDefect : ℝ :=
  responseMatrixAction q C A c (fun c => highResponseProduct a V η g w φ c y) -
    highResponseQuadraticAction C a V η A g w φ c y

/-- Actual cardinal heat identity with the full response remainder at
every count, rather than a truncated count hypothesis. -/
theorem high_response_matrix_heat_with_defect
    (hC : C ≠ 0) (hA : ∀ i j, A i j = A j i)
    (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ)
    (y : Fin n → Fin 3) (d : Fin n → ℝ)
    (hdiag : ∀ i l, spatialFrameCovariance A φ i l = if i = l then d i else 0) :
    responseMatrixAction q C A c (fun c => highResponseProduct a V η g w φ c y) =
      η ^ 2 * ∑ i, (w i) ^ 2 * d i * highResponseVarianceTerm a V η g w φ c y i +
        highResponseDefect q C a V η A g w φ c y := by
  unfold highResponseDefect
  rw [(show highResponseQuadraticAction C a V η A g w φ c y =
    η ^ 2 * ∑ i, (w i) ^ 2 * d i * highResponseVarianceTerm a V η g w φ c y i by
    rw [high_response_quadratic_eq_exact_rule]
    exact high_response_matrix_heat n le_rfl C a V η A hC hA g w φ c y d hdiag)]
  ring

/-- The remainder constant is explicit and independent of count and
frame dimension. -/
def highResponseRemainderConstant : ℝ :=
  2 * C ^ 2 * (∑ j : Fin (2 * q + 2), |responseWeight j|) *
    (2 * highResponseDerivativeBudget a ρ) ^ (2 * q + 2)

include hq hC ha hη hρ hηρ hc hg hw hφ hp

variable {φ}

theorem high_response_defect_abs_bound :
    |highResponseDefect q C a V η A g w φ c y| ≤
      highResponseRemainderConstant q C a ρ * (∑ k, ∑ l, |A k l|) *
        (n : ℝ) ^ (2 * q + 2) * η ^ (2 * q + 2) := by
  obtain ⟨hB, hMean, hSecond⟩ := highResponseDerivativeBudget_guards a ρ
  let B' := highResponseDerivativeBudget a ρ
  have h :
      |responseMatrixAction q C A c (fun c => highResponseProduct a V η g w φ c y) -
        highResponseQuadraticAction C a V η A g w φ c y| ≤
        (2 * C ^ 2 * ∑ k, ∑ l, |A k l|) *
          ((∑ j : Fin (2 * q + 2), |responseWeight j|) *
            ((n : ℝ) * (2 * η * B')) ^ (2 * q + 2)) := by
    unfold responseMatrixAction highResponseQuadraticAction
    rw [show covarianceAction C A
        (fun v => ∑ j : Fin (2 * q + 2), responseWeight j *
          highResponseProduct a V η g w φ (coefficientReset c v (responseNode q j)) y) -
        covarianceAction C A
          (fun v => (responseLinePolynomial a V (coefficientRegression η g w φ c)
            (coefficientDirection η w φ c v) y).coeff 2) =
        covarianceAction C A (fun v =>
          (∑ j : Fin (2 * q + 2), responseWeight j *
            highResponseProduct a V η g w φ (coefficientReset c v (responseNode q j)) y) -
          (responseLinePolynomial a V (coefficientRegression η g w φ c)
            (coefficientDirection η w φ c v) y).coeff 2) by
      simp only [covarianceAction, mul_sub, Finset.sum_sub_distrib]]
    apply covarianceAction_abs_le
    intro k l s t
    let v := covarianceAtom C k l s t
    have hv := covarianceAtom_mem_ball C hC k l s t
    simp only [highResponseProduct, coefficientRegression_reset]
    apply response_scalar_high_order_remainder q hq
      ha hη hρ hB hMean hSecond
    · exact fun z hz i => coefficient_regression_reset_abs_le hη hηρ hz
        hc hv hg hw hφ
    · exact fun z hz i u => hp _
        (coefficient_regression_reset_abs_le hη hηρ hz hc hv hg hw hφ) u
    · exact fun i => coefficient_direction_abs_le hη hc hv hw hφ
  apply h.trans_eq
  unfold highResponseRemainderConstant
  ring

end SpatialRemainder
end

section
/-! The actual joint signed measure of density, separated-representation,
and response marks used by the high-smoothness local update. -/

section SignedDensity
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Integration against an actual real weighted signed measure, for a
bounded measurable observable. The signed-density integral identity is
derived from its positive and negative parts. -/
theorem signedDensity_integral {w : X → ℝ} (hw : Integrable w μ) (hmw : Measurable w)
    {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hbound : ∀ x, ‖f x‖ ≤ M) :
    (∫ᵛ x, f x ∂<•(μ.withDensityᵥ w)) = ∫ x, w x * f x ∂μ := by
  let μp := μ.withDensity (fun x => ENNReal.ofReal (w x))
  let μn := μ.withDensity (fun x => ENNReal.ofReal (-w x))
  letI : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral
  letI : IsFiniteMeasure μn := isFiniteMeasure_withDensity_ofReal hw.neg.hasFiniteIntegral
  have hpv : μp.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using (integrable_const M).mono' hf.aestronglyMeasurable
        (Filter.Eventually.of_forall hbound)
  have hnv : μn.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using (integrable_const M).mono' hf.aestronglyMeasurable
        (Filter.Eventually.of_forall hbound)
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hw,
    VectorMeasure.integral_sub_vectorMeasure hpv hnv, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  dsimp only [μp, μn]
  have hmn : Measurable (fun x => ENNReal.ofReal (-w x)) := hmw.neg.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmw.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    integral_withDensity_eq_integral_toReal_smul hmn
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  rw [← integral_sub (hw.pos_part.mul_bdd hf.aestronglyMeasurable (Filter.Eventually.of_forall hbound))
    (hw.neg_part.mul_bdd hf.aestronglyMeasurable (Filter.Eventually.of_forall hbound))]
  grind

end SignedDensity

section FiniteProduct
variable {Z I : Type*} [MeasurableSpace Z] [MeasurableSpace I]
  [Fintype I] [MeasurableSingletonClass I]

theorem finite_count_integrable {f : I → ℝ} : Integrable f Measure.count := by
  fun_prop

theorem joint_finite_integrable {σ : Measure Z} [IsFiniteMeasure σ] {f : Z × I → ℝ}
    (hf : ∀ i, Measurable (fun ζ => f (ζ, i)))
    (hi : ∀ i, Integrable (fun ζ => f (ζ, i)) σ) :
    Integrable f (σ.prod Measure.count) := by
  apply (integrable_prod_iff (measurable_from_prod_countable_left hf).aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun ζ => finite_count_integrable), ?_⟩
  simp only [integral_count]
  exact integrable_finsetSum _ (fun i _ => (hi i).norm)

end FiniteProduct

abbrev HighDensityMarkIndex (m r D : ℕ) :=
  Fin (m + r + 1) × (Fin r → Fin (derivativeOrder D + 1))

section
variable (ι : Type*) (m r D q : ℕ)

abbrev HighResponseMarkIndex := (ι × ι) × (Bool × Bool) × Fin (2 * q + 2)

abbrev HighPacketMarkIndex :=
  HighDensityMarkIndex m r D × HighResponseMarkIndex ι q

end

section Packet
variable {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

section
variable (C : ℝ) {q : ℕ} (A : ι → ι → ℝ) (h : HighResponseMarkIndex ι q)

def highResponseMarkAtom :
    ℝ × (ι → ℝ) :=
  (responseNode q h.2.2, covarianceAtom C h.1.1 h.1.2 h.2.1.1 h.2.1.2)

variable (q)

def highResponseMarkWeight : ℝ :=
  responseWeight h.2.2 * covarianceWeight C A h.1.1 h.1.2 h.2.1.1 h.2.1.2

end

section
variable {σ : Measure Z} (a b : ℝ) (m r D q : ℕ) (C : ℝ) (A : Z → ι → ι → ℝ)
  (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ) (h : HighPacketMarkIndex ι m r D q)

def highPacketMarkWeight
    (e : Z × HighPacketMarkIndex ι m r D q) : ℝ :=
  densityPacketWeight a b m r D e.2.1 * highResponseMarkWeight C q (A e.1) e.2.2

include hA

variable {a b m r A}

theorem highPacketMarkWeight_slice_measurable :
    Measurable (fun ζ => highPacketMarkWeight a b m r D q C A (ζ, h)) := by
  dsimp [highPacketMarkWeight, highResponseMarkWeight, covarianceWeight]
  fun_prop

theorem highPacketMarkWeight_measurable :
    Measurable (highPacketMarkWeight a b m r D q C A) :=
  measurable_from_prod_countable_left (highPacketMarkWeight_slice_measurable D q C hA)

include hcost

theorem highPacketMarkWeight_slice_integrable :
    Integrable (fun ζ => highPacketMarkWeight a b m r D q C A (ζ, h)) σ := by
  dsimp [highPacketMarkWeight, highResponseMarkWeight, covarianceWeight]
  exact (((((separatedMatrix_entry_integrable σ A hA hcost h.2.1.1 h.2.1.2).const_mul
    (C ^ 2 / 2)).mul_const (fairSign h.2.2.1.1)).mul_const (fairSign h.2.2.1.2)).const_mul
      (responseWeight h.2.2.2)).const_mul (densityPacketWeight a b m r D h.1)

end

section
variable {σ : Measure Z} [IsFiniteMeasure σ] (a b : ℝ) (ha : 0 < a) (hab : a < b)
  (m r D : ℕ) (hr : 1 ≤ r) (q : ℕ) (C : ℝ) {A : Z → ι → ι → ℝ}
  (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ)
include hA hcost in
theorem highPacketMarkWeight_integrable :
    Integrable (highPacketMarkWeight a b m r D q C A) (σ.prod Measure.count) :=
  joint_finite_integrable (highPacketMarkWeight_slice_measurable D q C hA)
    (highPacketMarkWeight_slice_integrable D q C hA hcost)

/-- The original joint Xi packet as a genuine signed measure, represented
on the finite atom indices together with the actual positive sigma mark. -/
def highPacketSignedMeasure (σ : Measure Z) (a b : ℝ) (m r D q : ℕ) (C : ℝ)
    (A : Z → ι → ι → ℝ) : SignedMeasure (Z × HighPacketMarkIndex ι m r D q) :=
  (σ.prod Measure.count).withDensityᵥ (highPacketMarkWeight a b m r D q C A)

variable {m r D}

include hA hcost in
theorem highPacketSignedMeasure_integral
    {F : Z × HighPacketMarkIndex ι m r D q → ℝ}
    (hF : ∀ h, Measurable (fun ζ => F (ζ, h))) (M : ℝ)
    (hBound : ∀ ζ h, ‖F (ζ, h)‖ ≤ M) :
    (∫ᵛ e, F e ∂<•(highPacketSignedMeasure σ a b m r D q C A)) =
      ∫ ζ, ∑ h : HighPacketMarkIndex ι m r D q,
        highPacketMarkWeight a b m r D q C A (ζ, h) * F (ζ, h) ∂σ := by
  have hw := highPacketMarkWeight_integrable a b m r D q C hA hcost
  have hmF := measurable_from_prod_countable_left hF
  have hb : ∀ e : Z × HighPacketMarkIndex ι m r D q, ‖F e‖ ≤ M := fun e => hBound e.1 e.2
  rw [highPacketSignedMeasure, signedDensity_integral hw
    (highPacketMarkWeight_measurable D q C hA) hmF hb,
    integral_prod _ (hw.mul_bdd hmF.aestronglyMeasurable (Filter.Eventually.of_forall hb))]
  simp only [integral_count]

theorem highResponseMark_action (A : ι → ι → ℝ)
    (c : ι → ℝ) (Φ : (ι → ℝ) → ℝ) :
    (∑ h : HighResponseMarkIndex ι q, highResponseMarkWeight C q A h *
      Φ (coefficientReset c (highResponseMarkAtom C h).2 (highResponseMarkAtom C h).1)) =
      responseMatrixAction q C A c Φ := by
  simp only [Fintype.sum_prod_type, highResponseMarkWeight, highResponseMarkAtom,
    responseMatrixAction, covarianceAction, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  grind

variable {q}

def highPacketObservable (c : ι → ℝ)
    (G : Z → ℝ → (Fin r → ℝ) → ℝ) (Φ : (ι → ℝ) → ℝ)
    (e : Z × HighPacketMarkIndex ι m r D q) : ℝ :=
  G e.1 (densityPacketAtom a b m r D e.2.1).1 (densityPacketAtom a b m r D e.2.1).2 *
    Φ (coefficientReset c (highResponseMarkAtom C e.2.2).2 (highResponseMarkAtom C e.2.2).1)

theorem highPacketObservable_finite_action
    (c : ι → ℝ)
    (G : Z → ℝ → (Fin r → ℝ) → ℝ) (Φ : (ι → ℝ) → ℝ) {ζ : Z} :
    (∑ h : HighPacketMarkIndex ι m r D q,
      highPacketMarkWeight a b m r D q C A (ζ, h) * highPacketObservable a b C c G Φ (ζ, h)) =
      densityPacketAction a b m D (fun z ε => G ζ z ε * responseMatrixAction q C (A ζ) c Φ) := by
  rw [Fintype.sum_prod_type]
  have he (h : HighDensityMarkIndex m r D) :
      (∑ v : HighResponseMarkIndex ι q,
        highPacketMarkWeight a b m r D q C A (ζ, (h, v)) *
          highPacketObservable a b C c G Φ (ζ, (h, v))) =
      densityPacketWeight a b m r D h *
        (G ζ (densityPacketAtom a b m r D h).1 (densityPacketAtom a b m r D h).2 *
          responseMatrixAction q C (A ζ) c Φ) := by
    rw [← highResponseMark_action]
    simp only [Finset.mul_sum, highPacketMarkWeight, highPacketObservable]
    grind
  simp_rw [he]
  let f := fun z ε => G ζ z ε * responseMatrixAction q C (A ζ) c Φ
  have hi :
      (∫ᵛ e, f e.1 e.2 ∂<•(densityPacketSignedRule a b m r D)) =
        densityPacketAction a b m D f := by
    rw [densityPacketSignedRule, atomicSignedRule_integral]
    simp only [Fintype.sum_prod_type, densityPacketWeight, densityPacketAtom,
      densityPacketAction, densityDerivativeAction]
    simp only [Finset.mul_sum, mul_assoc]
  rw [densityPacketSignedRule, atomicSignedRule_integral] at hi
  exact hi

include hA hcost

/-- The joint signed integral equals the actual iterated Xi action used
in the local-row theorem. -/
theorem highPacketSignedMeasure_factor_integral
    {c : ι → ℝ} {G : Z → ℝ → (Fin r → ℝ) → ℝ}
    (hG : ∀ z ε, Measurable (fun ζ => G ζ z ε)) {L : ℝ} (hL : 0 ≤ L)
    (hGbound : ∀ (ζ : Z) (h : HighDensityMarkIndex m r D),
      |G ζ (densityPacketAtom a b m r D h).1 (densityPacketAtom a b m r D h).2| ≤ L)
    {Φ : (ι → ℝ) → ℝ} {M : ℝ}
    (hΦ : ∀ h : HighResponseMarkIndex ι q,
      |Φ (coefficientReset c (highResponseMarkAtom C h).2 (highResponseMarkAtom C h).1)| ≤ M) :
    (∫ᵛ e, highPacketObservable a b C c G Φ e
      ∂<•(highPacketSignedMeasure σ a b m r D q C A)) =
      highSeparatedPacketAction σ a b m r D q C A c G Φ := by
  have hmF (h : HighPacketMarkIndex ι m r D q) :
      Measurable (fun ζ => highPacketObservable a b C c G Φ (ζ, h)) := by
    change Measurable (fun ζ => G ζ (densityPacketAtom a b m r D h.1).1
      (densityPacketAtom a b m r D h.1).2 *
        Φ (coefficientReset c (highResponseMarkAtom C h.2).2 (highResponseMarkAtom C h.2).1))
    fun_prop
  rw [highPacketSignedMeasure_integral a b q C hA hcost
    hmF (L * M)]
  · simp only [highPacketObservable_finite_action, highSeparatedPacketAction]
  · intro ζ h
    rw [highPacketObservable, Real.norm_eq_abs, abs_mul]
    bound

omit hA hcost

theorem highResponseMark_variation (A : ι → ι → ℝ) :
    (∑ h : HighResponseMarkIndex ι q, |highResponseMarkWeight C q A h|) =
      (∑ h : Fin (2 * q + 2), |responseWeight h|) * (2 * C ^ 2 * ∑ i, ∑ j, |A i j|) := by
  simp only [highResponseMarkWeight, Fintype.sum_prod_type, abs_mul]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [covariance_weight_variation]

theorem highPacketMarkWeight_variation
    (ζ : Z) :
    (∑ h : HighPacketMarkIndex ι m r D q, |highPacketMarkWeight a b m r D q C A (ζ, h)|) =
      (∑ h : HighDensityMarkIndex m r D, |densityPacketWeight a b m r D h|) *
        (∑ h : Fin (2 * q + 2), |responseWeight h|) * (2 * C ^ 2) * separatedMatrixCost A ζ := by
  rw [Fintype.sum_prod_type]
  simp only [highPacketMarkWeight, abs_mul]
  simp_rw [← Finset.mul_sum, highResponseMark_variation]
  rw [← Finset.sum_mul]
  unfold separatedMatrixCost
  ring

include hA hcost

/-- Exact raw-atom variation of Xi: the density packet cost, fixed scalar
response cost and signed covariance cost multiply the actual representation cost. -/
theorem highPacketSignedMeasure_totalVariation :
    ((highPacketSignedMeasure σ a b m r D q C A).variation univ).toReal =
      (∑ h : HighDensityMarkIndex m r D, |densityPacketWeight a b m r D h|) *
        (∑ h : Fin (2 * q + 2), |responseWeight h|) * (2 * C ^ 2) *
          ∫ ζ, separatedMatrixCost A ζ ∂σ := by
  have highPacketSignedMeasure_variation :
      ((highPacketSignedMeasure σ a b m r D q C A).variation univ).toReal =
        ∫ ζ, ∑ h : HighPacketMarkIndex ι m r D q,
          |highPacketMarkWeight a b m r D q C A (ζ, h)| ∂σ := by
    have hw := highPacketMarkWeight_integrable a b m r D q C hA hcost
    rw [highPacketSignedMeasure, Measure.variation_withDensityᵥ hw,
      withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    rw [← integral_norm_eq_lintegral_enorm hw.aestronglyMeasurable,
      integral_prod _ hw.norm]
    simp only [integral_count, Real.norm_eq_abs]
  rw [highPacketSignedMeasure_variation]
  simp only [highPacketMarkWeight_variation]
  rw [integral_const_mul]

omit hA hcost
include hab hr

include ha

variable (m r)

theorem densityPacketWeight_exponential_cost
    (hD : 1 ≤ D) :
    (∑ h : HighDensityMarkIndex m r D, |densityPacketWeight a b m r D h|) ≤
      (Real.exp (1 + exteriorTau ((a + b) / (b - a))) * |b / densityMargin a b 0|) ^ r *
        (D : ℝ) ^ r * Real.exp ((m : ℝ) * exteriorTau ((a + b) / (b - a))) := by
  have he := atomicSignedRule_totalVariation_eq (densityPacketAtom a b m r D)
    (densityPacketWeight a b m r D) (by
        intro e f he
        apply Prod.ext
        · exact (exteriorNode_strictAnti a b hab (by omega)).injective (congrArg Prod.fst he)
        · funext l
          exact (lobattoNode_strictAnti (by unfold derivativeOrder; omega)).injective
            (congrArg (fun e : ℝ × (Fin r → ℝ) => e.2 l) he))
  rw [← he]
  apply (densityPacketSignedRule_totalVariation_bound a b ha hab m r D hr hD).trans
  calc
    _ ≤ Real.exp (r : ℝ) * |b / densityMargin a b 0| ^ r *
        Real.exp ((m + r : ℕ) * exteriorTau ((a + b) / (b - a))) * (D : ℝ) ^ r := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine mul_le_mul (densityPacketPrefactor_abs_le a b r) ?_ (Real.cosh_pos _).le
        (mul_nonneg (Real.exp_pos _).le (by positivity))
      rw [← exterior_rule_variation ha hab (by omega)]
      exact exterior_rule_variation_le_exp ha hab (by omega)
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have heq : Real.exp (r : ℝ) *
          Real.exp ((m + r : ℕ) * exteriorTau ((a + b) / (b - a))) =
          Real.exp ((r : ℝ) * (1 + exteriorTau ((a + b) / (b - a)))) *
            Real.exp ((m : ℝ) * exteriorTau ((a + b) / (b - a))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        ring
      grind

omit hr

variable (q)

theorem highPacketSignedMeasure_exponential_cost
    (hr : 1 ≤ r) (hD : 1 ≤ D)
    (C : ℝ) {A : Z → ι → ι → ℝ} (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
    (hcost : Integrable (separatedMatrixCost A) σ) :
    ((highPacketSignedMeasure σ a b m r D q C A).variation univ).toReal ≤
      ((Real.exp (1 + exteriorTau ((a + b) / (b - a))) * |b / densityMargin a b 0|) ^ r *
        (D : ℝ) ^ r * Real.exp ((m : ℝ) * exteriorTau ((a + b) / (b - a)))) *
          (∑ h : Fin (2 * q + 2), |responseWeight h|) * (2 * C ^ 2) *
            ∫ ζ, separatedMatrixCost A ζ ∂σ := by
  rw [highPacketSignedMeasure_totalVariation a b C hA hcost]
  apply mul_le_mul_of_nonneg_right
  · apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right (densityPacketWeight_exponential_cost a b ha hab m r hr hD)
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    positivity
  · apply integral_nonneg
    intro ζ
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (A ζ i j)))

omit ha hab
include hA hcost

theorem highPacketSignedMeasure_zero_mass :
    highPacketSignedMeasure σ a b m r D q C A univ = 0 := by
  have hw := highPacketMarkWeight_integrable a b m r D q C hA hcost
  rw [highPacketSignedMeasure, withDensityᵥ_apply hw MeasurableSet.univ, Measure.restrict_univ,
    integral_prod _ hw]
  simp only [integral_count]
  have hz (ζ : Z) : (∑ h : HighPacketMarkIndex ι m r D q,
      highPacketMarkWeight a b m r D q C A (ζ, h)) = 0 := by
    simpa only [highPacketObservable, mul_one, mul_zero, responseMatrixAction_zero_mass,
      densityPacketAction_zero] using highPacketObservable_finite_action a b C (fun _ => 0)
          (fun _ _ _ => 1) (fun _ => 1)
  simp only [hz, integral_zero]

end

variable {α : Type*} [DecidableEq α]

end Packet
end

end NearlyMinimax
