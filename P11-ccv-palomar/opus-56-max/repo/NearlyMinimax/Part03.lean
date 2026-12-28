module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part02

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
/-- Differentiation in the variance of observation `i` only. -/
def patchVarianceTerm (n a V η) (g w : Fin n → ℝ)
    (y : Fin n → Fin 3) (z i) :=
  ternaryVarianceDerivative a (y i) *
    ∏ k ∈ Finset.univ.erase i,
      ternaryMass a (g k + η * w k * z) V (y k)

/-- A variance derivative has zero total mass, observation by observation. -/
theorem patch_variance_term_sum_zero (n a V η g w z i) :
    ∑ y : Fin n → Fin 3, patchVarianceTerm n a V η g w y z i = 0 := by
  have patch_variance_term_eq_product (y) : patchVarianceTerm n a V η g w y z i =
    ∏ k : Fin n, if k = i then ternaryVarianceDerivative a (y k)
      else ternaryMass a (g k + η * w k * z) V (y k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp
    unfold patchVarianceTerm
    congr 1
    apply Finset.prod_congr rfl
    grind
  simp_rw [patch_variance_term_eq_product]
  rw [← Fintype.prod_sum fun k yk =>
    if k = i then ternaryVarianceDerivative a yk
      else ternaryMass a _ V yk]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Fin.sum_univ_succ, ternaryVarianceDerivative]
  ring

/-- First derivative of a finite product, in the product-rule representation. -/
def finiteProductFirst [DecidableEq ι] (s)
    (q d : ι → ℝ → ℝ) (z) :=
  ∑ i ∈ s, (∏ j ∈ s.erase i, q j z) * d i z

/-- Second derivative obtained by differentiating that product rule. -/
def finiteProductSecond [DecidableEq ι] (s)
    (q d e : ι → ℝ → ℝ) (z) :=
  ∑ i ∈ s, ((∑ j ∈ s.erase i, (∏ k ∈ (s.erase i).erase j, q k z) * d j z) * d i z +
    (∏ j ∈ s.erase i, q j z) * e i z)

/-- This is the actual first derivative, rather than just a formal expression. -/
theorem finite_product_hasDerivAt [DecidableEq ι] (s)
    (q d : ι → ℝ → ℝ) (z) (hq : ∀ i ∈ s, HasDerivAt (q i) (d i z) z) :
    HasDerivAt (fun u => ∏ i ∈ s, q i u) (finiteProductFirst s q d z) z := HasDerivAt.fun_finset_prod hq

/-- This is the actual derivative of the first product derivative. -/
theorem finite_product_first_hasDerivAt [DecidableEq ι] (s)
    (q d e : ι → ℝ → ℝ) (z)
    (hq : ∀ i ∈ s, HasDerivAt (q i) (d i z) z)
    (hd : ∀ i ∈ s, HasDerivAt (d i) (e i z) z) :
    HasDerivAt (finiteProductFirst s q d) (finiteProductSecond s q d e z) z := by
  apply HasDerivAt.fun_sum
  intro i hi
  exact (HasDerivAt.fun_finset_prod
      (by grind)).mul (by tauto)

private theorem abs_finite_product_le_one (s) (q : ι → ℝ)
    (hq : ∀ i ∈ s, |q i| ≤ 1) : |∏ i ∈ s, q i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (by simp) hq

/-- A second product derivative has at most a quadratic factor-count cost. -/
theorem finite_product_second_abs_bound [DecidableEq ι] (s)
    (q d e : ι → ℝ → ℝ) (z B1 B2) (hB1 : 0 ≤ B1) (_hB2 : 0 ≤ B2)
    (hq : ∀ i ∈ s, |q i z| ≤ 1) (hd : ∀ i ∈ s, |d i z| ≤ B1)
    (he : ∀ i ∈ s, |e i z| ≤ B2) :
    |finiteProductSecond s q d e z| ≤ s.card * (s.card * B1 ^ 2 + B2) := by
  calc
    _ ≤ ∑ i ∈ s, |(∑ j ∈ s.erase i, (∏ k ∈ (s.erase i).erase j, q k z) * d j z) * d i z +
        (∏ j ∈ s.erase i, q j z) * e i z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ((s.card : ℝ) * B1 ^ 2 + B2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hfirst : |finiteProductFirst (s.erase i) q d z| ≤ (s.erase i).card * B1 := by
        calc
          _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i' ∈ (s.erase i), B1 := by
            apply Finset.sum_le_sum
            intro i' hi
            rw [abs_mul]
            calc
              _ ≤ _ := mul_le_mul (by grind [abs_finite_product_le_one]) (by grind) (abs_nonneg _) (by norm_num)
              _ = B1 := one_mul B1
          _ = _ := by simp
      have hcard : ((s.erase i).card : ℝ) ≤ s.card := by
        simp_all
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ s.card * B1 * B1 + 1 * B2 := by
          rw [abs_mul, abs_mul]
          exact add_le_add
            (mul_le_mul (hfirst.trans (by gcongr)) (by grind) (abs_nonneg _) (by positivity))
            (mul_le_mul (by grind [abs_finite_product_le_one]) (by grind) (abs_nonneg _) (by norm_num))
        _ = _ := by ring
    _ = _ := by simp; ring

/-- Uniform regression-direction derivative bound on an admissible bounded field. -/
theorem ternary_mean_derivative_abs_bound (a f ρ) (ha : 0 < a) (hρ : 0 ≤ ρ)
    (hf : |f| ≤ ρ) (y) :
    |ternaryMeanDerivative a f y| ≤ (2 * ρ + a) / a ^ 2 := by
  have ha2 := sq_pos_of_pos ha
  have hhalf : (2 * ρ + a) / (2 * a ^ 2) ≤ (2 * ρ + a) / a ^ 2 :=
    div_le_div₀ (by positivity) le_rfl ha2 (by nlinarith)
  fin_cases y
  · change |(2 * f - a) / (2 * a ^ 2)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * a ^ 2)]
    exact (div_le_div_of_nonneg_right (by
    grind) (by positivity)).trans hhalf
  · change |-(2 * f) / a ^ 2| ≤ _
    rw [abs_div]
    norm_num
    exact div_le_div_of_nonneg_right (by linarith) ha2.le
  · change |(2 * f + a) / (2 * a ^ 2)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * a ^ 2)]
    exact (div_le_div_of_nonneg_right (by
    grind) (by positivity)).trans hhalf

/-- Uniform second derivative bound, independent of the regression value. -/
theorem ternary_mean_second_derivative_abs_bound (a) (ha : 0 < a) (y) :
    |ternaryMeanSecondDerivative a y| ≤ 2 / a ^ 2 := by
  fin_cases y
  · change |1 / a ^ 2| ≤ _
    grind
  · change |-2 / a ^ 2| ≤ _
    grind
  · change |1 / a ^ 2| ≤ _
    grind

/-- Uniform variance derivative bound. -/
theorem ternary_variance_derivative_abs_bound (a) (ha : 0 < a) (y) :
    |ternaryVarianceDerivative a y| ≤ 1 / a ^ 2 := by
  have ha2 := sq_pos_of_pos ha
  fin_cases y
  · change |1 / (2 * a ^ 2)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * a ^ 2), abs_one]
    exact div_le_div₀ (by simp) le_rfl ha2
      (by linarith)
  · change |-1 / a ^ 2| ≤ _
    grind
  · change |1 / (2 * a ^ 2)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * a ^ 2), abs_one]
    exact div_le_div₀ (by simp) le_rfl ha2
      (by linarith)

section
open Polynomial
/-- A ternary response on an affine regression line, as an actual polynomial. -/
def ternaryLinePolynomial (a f V δ y) :=
  C (ternaryMass a f V y) + monomial 1 (δ * ternaryMeanDerivative a f y) +
    monomial 2 (δ ^ 2 * ternaryVarianceDerivative a y)

theorem ternary_line_polynomial_eval (a f V δ z y) :
    (ternaryLinePolynomial a f V δ y).eval z = ternaryMass a (f + z * δ) V y := by
  fin_cases y <;> simp [ternaryLinePolynomial, ternaryMass, ternaryMeanDerivative, ternaryVarianceDerivative] <;> ring

/-- Complete finite product likelihood on the same line. -/
def responseLinePolynomial (n a V) (f δ : Fin n → ℝ)
    (y : Fin n → Fin 3) := ∏ i, ternaryLinePolynomial a (f i) V (δ i) (y i)

theorem response_line_polynomial_eval (n a V f δ y z) :
    (responseLinePolynomial n a V f δ y).eval z =
      ∏ i, ternaryMass a (f i + z * δ i) V (y i) := by
  simp [responseLinePolynomial, eval_prod]
  simp [ternary_line_polynomial_eval]

theorem ternary_line_polynomial_natDegree (a f V δ y) :
    (ternaryLinePolynomial a f V δ y).natDegree ≤ 2 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_monomial_le _).trans (by norm_num))
  · exact natDegree_monomial_le _

theorem response_line_polynomial_natDegree (n a V f δ y) : (responseLinePolynomial n a V f δ y).natDegree ≤ 2 * n := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum (by simp [ternary_line_polynomial_natDegree])
    _ = _ := by simp [mul_comm]

/-- Exact cardinal quadratic extraction of the genuine likelihood through
count q, including arbitrary offsets and incoming regression fields. -/
theorem response_line_rule_exact (q n a V f δ y) (hn : n ≤ q) :
    ∑ j : Fin _, responseWeight q j *
      ∏ i, ternaryMass a (f i + responseNode q j * δ i) V (y i) =
      (responseLinePolynomial n a V f δ y).coeff 2 := by
  simpa [response_line_polynomial_eval] using response_rule_exact q
    (responseLinePolynomial n a V f δ y)
    (degree_le_natDegree.trans_lt (by
      exact_mod_cast by grind [response_line_polynomial_natDegree]))

/-- Formal quadratic coefficient equals half the genuine second directional
product derivative, so its heat contraction can be evaluated explicitly. -/
theorem response_line_quadratic_coefficient (n a V f δ y) :
    2 * (responseLinePolynomial n a V f δ y).coeff 2 =
      finiteProductSecond Finset.univ
        (fun i z => ternaryMass a (f i + z * δ i) V (y i))
        (fun i z => δ i * ternaryMeanDerivative a (f i + z * δ i) (y i))
        (fun i _ => δ i ^ 2 * ternaryMeanSecondDerivative a (y i)) 0 := by
  let Q := responseLinePolynomial n a V f δ y
  let H := fun i z => ternaryMass a (f i + z * δ i) V (y i)
  let D := fun i z => δ i * ternaryMeanDerivative a (f i + z * δ i) (y i)
  let E : Fin n → ℝ → ℝ := fun i _ => δ i ^ 2 * ternaryMeanSecondDerivative a (y i)
  have hH (i : Fin n) (z : ℝ) : HasDerivAt (H i) (D i z) z := by
    have h := (ternary_hasDerivAt_mean a _ V (y i)).comp z
      (((hasDerivAt_id z).mul_const (δ i)).const_add (f i))
    exact h.congr_deriv (by dsimp [D]; ring)
  have hD i z : HasDerivAt (D i) (E i z) z := by
    have h := ((ternary_hasDerivAt_mean_derivative a _ (y i)).comp z
      (((hasDerivAt_id z).mul_const (δ i)).const_add (f i))).const_mul (δ i)
    grind
  have hQ z : HasDerivAt (Q.eval) (finiteProductFirst Finset.univ H D z) z := by
    simpa [Q, response_line_polynomial_eval] using
      finite_product_hasDerivAt Finset.univ H D z (by tauto)
  have hd : (Q.derivative.eval) = finiteProductFirst Finset.univ H D := by
    funext z
    exact (Q.hasDerivAt z).unique (hQ z)
  have hsecond := finite_product_first_hasDerivAt Finset.univ H D E 0
    (by tauto) (by tauto)
  rw [← hd] at hsecond
  have he := (Q.derivative.hasDerivAt 0).unique hsecond
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative] at he
  grind

/-- The real scalar cardinal action has the all-count quadratic derivative
bound; its affine part cancels exactly by the proved moments. -/
theorem response_scalar_action_abs_bound (q) (H D E : ℝ → ℝ) (B) (hB : 0 ≤ B)
    (hH : ∀ z ∈ Icc 0 1, HasDerivAt H (D z) z)
    (hD : ∀ z ∈ Icc 0 1, HasDerivAt D (E z) z)
    (hE : ∀ z ∈ Icc 0 1, |E z| ≤ B)
    (hnodes : ∀ j, responseNode q j ∈ Icc 0 1) :
    |∑ j : Fin _, responseWeight q j * H (responseNode q j)| ≤
      (∑ j : Fin _, |responseWeight q j|) * B := by
  have he : ∑ j : Fin _, responseWeight q j * H (responseNode q j) =
      ∑ j : Fin _, responseWeight q j *
        (H (responseNode q j) - H 0 - responseNode q j * D 0) := by
    simp [mul_sub, ← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, response_zero_mass, (by simpa using response_rule_moments q 1 (by omega) : ∑ j : Fin _, responseWeight q j * responseNode q j = 0)]
    simp
  rw [he]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin _, |responseWeight q j| * B := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((by
        have hzero : 0 ∈ Icc (0 : ℝ) 1 := by norm_num
        have hDdiff u (hu : u ∈ Icc 0 1) : |D u - D 0| ≤ B := by
          have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun x hx => (hD x hx).hasDerivWithinAt)
            fun x hx => by exact hE x hx
            (convex_Icc _ 1) hzero hu
          simp at h
          have huabs : |u| ≤ 1 := by grind
          nlinarith
        let G := fun u => H u - H 0 - u * D 0
        have hG u hu : HasDerivAt G (D u - D 0) u :=
          (((hH u hu).sub_const _).sub ((hasDerivAt_id u).mul_const _)).congr_deriv (by ring)
        have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x hx => (hG x hx).hasDerivWithinAt)
          fun x hx => by exact hDdiff x hx
          (convex_Icc _ 1) hzero (hnodes j)
        have hzabs : |(responseNode q j)| ≤ 1 := by grind
        simp [G] at h
        nlinarith)) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

section Covariance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Incoming coefficients are reset by the actual scalar mark and covariance atom. -/
def coefficientReset (c v : ι → ℝ) (z : ℝ) : ι → ℝ :=
  fun i => (1 - z) * c i + z * v i

/-- The paper's B_A as a genuine finite signed action. -/
def responseMatrixAction (q C A c) (Φ : (ι → ℝ) → ℝ) :=
  covarianceAction C A fun v => ∑ j : Fin _,
    responseWeight q j * Φ (coefficientReset c v (responseNode q j))

theorem responseMatrixAction_zero_mass (q C A) (c : ι → ℝ) :
    responseMatrixAction q C A c (fun _ => 1) = 0 := by
  simp [responseMatrixAction, response_zero_mass, covarianceAction]

theorem responseNode_mem_unit (q j) :
    responseNode q j ∈ Icc 0 1 := by
  have hden : (0 : ℝ) < (2 * q + 1 : ℕ) := by positivity
  constructor
  · exact div_nonneg (by positivity) hden.le
  · apply (div_le_one hden).mpr
    exact_mod_cast by omega

omit [DecidableEq ι] in
theorem coefficientReset_mem_ball (C : ℝ) (c v : ι → ℝ) (z : ℝ)
    (hz : z ∈ Icc (0 : ℝ) 1)
    (hc : ∑ i, |c i| ≤ C⁻¹) (hv : ∑ i, |v i| ≤ C⁻¹) :
    (∑ i, |coefficientReset c v z i|) ≤ C⁻¹ := by
  calc
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply (abs_add_le _ _).trans_eq
      rw [abs_mul, abs_mul, abs_of_nonneg (by grind), abs_of_nonneg hz.1]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left hc (by grind)) (mul_le_mul_of_nonneg_left hv hz.1)
    _ = _ := by ring

/-- The finite spatial polynomial frame is evaluated without any abstract
smoothness or response assumptions. -/
def spatialFrameCovariance (A : ι → ι → ℝ) (φ : Fin n → ι → ℝ)
    (i l) := ∑ k, ∑ m, φ i k * φ l m * A k m

def coefficientRegression (η : ℝ) (g w : Fin n → ℝ)
    (φ : Fin n → ι → ℝ) (c : ι → ℝ) : Fin n → ℝ :=
  fun i => g i + η * w i * ∑ k, φ i k * c k

def coefficientDirection (η : ℝ) (w : Fin n → ℝ)
    (φ : Fin n → ι → ℝ) (c v : ι → ℝ) : Fin n → ℝ :=
  fun i => η * w i * ∑ k, φ i k * (v k - c k)

omit [DecidableEq ι] in
theorem coefficientRegression_reset {n : ℕ} (η : ℝ) (g w : Fin n → ℝ)
    (φ : Fin n → ι → ℝ) (c v : ι → ℝ) (z : ℝ) :
    coefficientRegression η g w φ (coefficientReset c v z) =
      fun i => coefficientRegression η g w φ c i + z * coefficientDirection η w φ c v i := by
  funext i
  have hs : ∑ k, φ i k * coefficientReset c v z k =
      ∑ k, φ i k * c k + z * (∑ k, φ i k * v k - ∑ k, φ i k * c k) := by
    calc
      _ = ∑ k, (φ i k * c k + z * (φ i k * v k - φ i k * c k)) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [coefficientReset]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [coefficientRegression, coefficientDirection, hs, mul_sub]
  ring

theorem covariance_direction_product (C η A)
    (hC : C ≠ 0) (hA : ∀ i j, A i j = A j i) (w φ) (c : ι → ℝ) (i l : Fin n) :
    covarianceAction C A (fun v => coefficientDirection η w φ c v i *
      coefficientDirection η w φ c v l) = η ^ 2 * w i * w l * spatialFrameCovariance A φ i l := by
  have he : (fun v => coefficientDirection η w φ c v i * coefficientDirection η w φ c v l) =
      fun v => η ^ 2 * w i * w l *
        ∑ k, ∑ m, φ i k * φ l m * ((v k - c k) * (v m - c m)) := by
    funext v
    simp [coefficientDirection, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    grind
  rw [he, covarianceAction_mul, covarianceAction_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [covarianceAction_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [covarianceAction_mul, (by
    have hf : (fun v : ι → ℝ => (v k - c k) * (v m - c m)) =
        fun v => v k * v m + -c m * v k + -c k * v m + c k * c m * 1 := by
      grind
    rw [hf, covarianceAction_add, covarianceAction_add, covarianceAction_add,
      covarianceAction_mul, covarianceAction_mul, covarianceAction_mul,
      covariance_second_moment_symmetric C A hC hA, covariance_zero_mean,
      covariance_zero_mean, covariance_zero_mass]
    ring : covarianceAction C A (fun v => (v k - c k) * (v m - c m)) = A k m)]

/-- Real response likelihood of a single local coefficient state. -/
def highResponseProduct (a V η g w φ) (c : ι → ℝ) (y : Fin n → Fin 3) :=
  ∏ i, ternaryMass a (coefficientRegression η g w φ c i) V (y i)

/-- The exact finite signed response operator is its directional Hessian
contraction through count q. This comes from actual cardinal evaluation. -/
theorem high_response_matrix_second (q) (hn : n ≤ q)
    (C a V η A g w φ) (c : ι → ℝ) (y : Fin n → Fin 3) :
    responseMatrixAction q C A c (fun c => highResponseProduct a V η g w φ c y) =
      1 / 2 * covarianceAction C A fun v =>
        finiteProductSecond Finset.univ
          (fun i z => ternaryMass a (coefficientRegression η g w φ c i +
            z * coefficientDirection η w φ c v i) V (y i))
          (fun i z => coefficientDirection η w φ c v i * ternaryMeanDerivative a
            (coefficientRegression η g w φ c i + z * coefficientDirection η w φ c v i) (y i))
          (fun i _ => coefficientDirection η w φ c v i ^ 2 * ternaryMeanSecondDerivative a (y i)) 0 := by
  rw [← covarianceAction_mul]
  apply congrArg (covarianceAction C A)
  funext v
  simp only [highResponseProduct, coefficientRegression_reset]
  rw [response_line_rule_exact q n a V _ _ y hn]
  grind [response_line_quadratic_coefficient]

/-- The variance derivative before substituting a common variance. -/
def highResponseVarianceTerm (a V η g w φ) (c : ι → ℝ) (y : Fin n → Fin 3) (i) :=
  ternaryVarianceDerivative a (y i) * ∏ l ∈ Finset.univ.erase i,
    ternaryMass a (coefficientRegression η g w φ c l) V (y l)

/-- Spatial cardinal covariance cancels every off-diagonal product derivative.
This is the actual heat identity of the realized finite signed update. -/
theorem high_response_matrix_heat (q) (hn : n ≤ q)
    (C a V η A) (hC : C ≠ 0) (hA : ∀ i j, A i j = A j i)
    (g w φ) (c : ι → ℝ) (y)
    (d : Fin n → ℝ)
    (hdiag : ∀ i l, spatialFrameCovariance A φ i l = if i = l then d i else 0) :
    responseMatrixAction q C A c (fun c => highResponseProduct a V η g w φ c y) =
      η ^ 2 * ∑ i, w i ^ 2 * d i * highResponseVarianceTerm a V η g w φ c y i := by
  let f := coefficientRegression η g w φ c
  let δ := coefficientDirection η w φ c
  let p := fun i => ternaryMass a (f i) V (y i)
  let m := fun i => ternaryMeanDerivative a (f i) (y i)
  let e := fun i => ternaryMeanSecondDerivative a (y i)
  let S := fun v => ∑ i : Fin n,
    (∑ l ∈ Finset.univ.erase i,
      (∏ k ∈ (Finset.univ.erase i).erase l, p k) *
        m l * m i * (δ v l * δ v i) +
      (∏ l ∈ Finset.univ.erase i, p l) * e i * (δ v i * δ v i))
  have hS v :
      finiteProductSecond Finset.univ
        (fun i z => ternaryMass a (f i + z * δ v i) V (y i))
        (fun i z => δ v i * ternaryMeanDerivative a (f i + z * δ v i) (y i))
        (fun i _ => δ v i ^ 2 * e i) 0 = S v := by
    simp only [finiteProductSecond, zero_mul, add_zero, S]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    · rw [Finset.sum_mul]
      grind
    ring
  rw [high_response_matrix_second q hn C a V η A g w φ c y]
  change 1 / 2 * covarianceAction C A
    (fun v => finiteProductSecond Finset.univ
      (fun i z => ternaryMass a (f i + z * δ v i) V _)
      (fun i z => δ v i * ternaryMeanDerivative a (f i + z * δ v i) _)
      (fun i _ => δ v i ^ 2 * e i) 0) = _
  simp_rw [hS]
  rw [covarianceAction_sum]
  have he i : covarianceAction C A
      (fun v => ∑ l ∈ Finset.univ.erase i,
        (∏ k ∈ (Finset.univ.erase i).erase l, p k) *
          m l * m i * (δ v l * δ v i) +
        (∏ l ∈ Finset.univ.erase i, p l) * e i * (δ v i * δ v i)) =
      2 * η ^ 2 * w i ^ 2 * d i * highResponseVarianceTerm a V η g w φ c y i := by
    rw [covarianceAction_add, covarianceAction_sum]
    have hcross l (hl : l ∈ Finset.univ.erase i) :
        covarianceAction C A (fun v =>
          (∏ k ∈ (Finset.univ.erase i).erase l, p k) * m l * m i *
            (δ v l * δ v i)) = 0 := by
      rw [covarianceAction_mul, covariance_direction_product C η A hC hA w φ c l i,
        hdiag l i, ite_eq_right (Finset.ne_of_mem_erase hl), mul_zero, mul_zero]
    rw [Finset.sum_eq_zero (by grind), zero_add, covarianceAction_mul,
      covariance_direction_product C η A hC hA w φ c i i, hdiag i i, ite_eq_left rfl]
    dsimp [e, highResponseVarianceTerm]
    rw [ternary_heat_identity]
    ring
  simp_rw [he]
  rw [Finset.mul_sum, Finset.mul_sum]
  ring

/-- All-count cardinal action bound propagated through the genuine product
likelihood. The assumptions are individual legality and displacement bounds. -/
theorem response_scalar_product_action_abs_bound (q n) (hn : 1 ≤ n)
    (a V η ρ) (f δ : Fin n → ℝ) (y : Fin n → Fin 3)
    (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hf : ∀ z ∈ Icc 0 1, ∀ i, |f i + z * δ i| ≤ ρ)
    (hp : ∀ z ∈ Icc 0 1, ∀ i u, 0 ≤ ternaryMass a (f i + z * δ i) V u)
    (hδ : ∀ i, |δ i| ≤ 2 * η) :
    |∑ j : Fin _, responseWeight q j *
      ∏ i, ternaryMass a (f i + responseNode q j * δ i) V (y i)| ≤
      (∑ j : Fin _, |responseWeight q j|) *
        (4 * (((2 * ρ + a) / a ^ 2) ^ 2 + 2 / a ^ 2) * n ^ 2 * η ^ 2) := by
  let H := fun i z => ternaryMass a (f i + z * δ i) V (y i)
  let D := fun i z => δ i * ternaryMeanDerivative a (f i + z * δ i) (y i)
  let E : Fin n → ℝ → ℝ := fun i _ => δ i ^ 2 * ternaryMeanSecondDerivative a (y i)
  let A := (2 * ρ + a) / a ^ 2
  let S := 2 / a ^ 2
  have hA : 0 ≤ A := by positivity
  have hS : 0 ≤ S := by positivity
  have hH (i : Fin n) (z : ℝ) : HasDerivAt (H i) (D i z) z := by
    have h := (ternary_hasDerivAt_mean a _ V (y i)).comp z
      (((hasDerivAt_id z).mul_const (δ i)).const_add (f i))
    exact h.congr_deriv (by dsimp [D]; ring)
  have hD i z : HasDerivAt (D i) (E i z) z := by
    have h := ((ternary_hasDerivAt_mean_derivative a _ (y i)).comp z
      (((hasDerivAt_id z).mul_const (δ i)).const_add (f i))).const_mul (δ i)
    grind
  have hHbound z (hz : z ∈ Icc 0 1) i : |H i z| ≤ 1 := by
    rw [abs_of_nonneg (by grind)]
    exact ternary_mass_le_one a _ V ha.ne' (by grind) _
  have hDbound z (hz : z ∈ Icc 0 1) i : |D i z| ≤ 2 * η * A := by
    rw [abs_mul]
    exact mul_le_mul (hδ i) (ternary_mean_derivative_abs_bound a _ ρ ha hρ (by grind) _)
      (abs_nonneg _) (by positivity)
  have hEbound z i : |E i z| ≤ 4 * η ^ 2 * S := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h := mul_le_mul (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hδ i) 2) (ternary_mean_second_derivative_abs_bound a ha (y i))
      (abs_nonneg _) (by positivity)
    linarith
  apply response_scalar_action_abs_bound q _ _
    _ _ (by positivity)
    (fun z hz => finite_product_hasDerivAt Finset.univ H D z (by tauto))
    (fun z hz => finite_product_first_hasDerivAt Finset.univ H D E z
      (by tauto) (by tauto)) _ (responseNode_mem_unit q)
  intro z hz
  have h := finite_product_second_abs_bound Finset.univ H D E z (2 * η * A) _
    (by positivity) (by positivity) (by grind)
    (by grind) fun i _ => hEbound z i
  simp at h
  have hnR : (1 : ℝ) ≤ n := by simp_all
  have hnn : 0 ≤ (n : ℝ) ^ 2 - n := by nlinarith
  have hmore := mul_nonneg hnn (mul_nonneg (sq_nonneg η) hS)
  linarith

/-- Matrix-response bound at every count, derived from legal frame resets
and the actual ternary product derivatives. -/
theorem high_response_matrix_all_count_bound (q) (hn : 1 ≤ n)
    (C a V η ρ) (hC : 0 < C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hηρ : η ≤ ρ / 2) (A g w φ c) (y : Fin n → Fin 3)
    (hc : ∑ k, |c k| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ / 2)
    (hw : ∀ i, |w i| ≤ 1)
    (hφ : ∀ v : ι → ℝ, ∑ k, |v k| ≤ C⁻¹ → ∀ i, |∑ k, φ i k * v k| ≤ 1)
    (hp : ∀ f, |f| ≤ ρ → ∀ u, 0 ≤ ternaryMass a f V u) :
    |responseMatrixAction q C A c fun c => highResponseProduct a V η g w φ c y| ≤
      (2 * C ^ 2 * ∑ k, ∑ l, |A k l|) *
        ((∑ j : Fin _, |responseWeight q j|) *
          (4 * (((2 * ρ + a) / a ^ 2) ^ 2 + 2 / a ^ 2) * n ^ 2 * η ^ 2)) := by
  apply covarianceAction_abs_le
  intro k l s t
  let v := covarianceAtom C k l s t
  have hv := covarianceAtom_mem_ball C hC k l s t
  let f := coefficientRegression η g w φ c
  let δ := coefficientDirection η w φ c v
  have hr z : coefficientRegression η g w φ _ =
      fun i => f i + z * δ i := coefficientRegression_reset η g w φ c v z
  have hδ i := by
    have hprof : |∑ k, φ i k * (v k - c k)| ≤ 2 := by
      simp [mul_sub]
      exact (abs_sub _ _).trans (by linarith [hφ v hv i, hφ c hc i])
    have hm : |η * w i| ≤ η := by
      rw [abs_mul, abs_of_nonneg hη]
      exact (mul_le_mul_of_nonneg_left (hw i) hη).trans_eq (mul_one η)
    change |η * w i * ∑ k, φ i k * (v k - c k)| ≤ 2 * η
    simpa using (mul_le_mul hm hprof (abs_nonneg _) hη).trans_eq (by ring)
  have hf (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (i : Fin n) : |f i + z * δ i| ≤ ρ := by
    rw [← congrFun (hr z) i]
    have hprof := hφ _ (coefficientReset_mem_ball C c v z hz hc hv) i
    change |g i + η * w i * ∑ k, φ i k * coefficientReset c v z k| ≤ ρ
    have hm : |η * w i| ≤ η := by
      rw [abs_mul, abs_of_nonneg hη]
      exact (mul_le_mul_of_nonneg_left (hw i) hη).trans_eq (mul_one η)
    have hpterm : |η * w i * ∑ k, φ i k * coefficientReset c v z k| ≤ η := by
      simpa using (mul_le_mul hm hprof (abs_nonneg _) hη).trans_eq (mul_one η)
    grind
  have he : ∑ j : Fin _, responseWeight q j *
      highResponseProduct a V η g w φ (coefficientReset c v (responseNode q j)) y =
      ∑ j : Fin _, responseWeight q j *
        ∏ i, ternaryMass a (f i + responseNode q j * δ i) V (y i) := by
    simp [highResponseProduct, hr]
  rw [he]
  exact response_scalar_product_action_abs_bound q n hn a V η ρ f δ y ha hη hρ hf
    (by grind) hδ

end Covariance
end

section ResponseIntegral
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fixed coefficients of the response action as a linear map of A. -/
def responseMatrixEntryCoefficient (q C c)
    (Φ : (ι → ℝ) → ℝ) (i j) :=
  ∑ s : Bool, ∑ t : Bool, C ^ 2 / 2 * fairSign s * fairSign t *
    ∑ h : Fin _, responseWeight q h *
      Φ (coefficientReset c (covarianceAtom C i j s t) (responseNode q h))

theorem responseMatrixAction_entry_sum (q C A c) (Φ : (ι → ℝ) → ℝ) :
    responseMatrixAction q C A c Φ =
      ∑ i, ∑ j, A i j * responseMatrixEntryCoefficient q C c Φ i j := by
  simp only [responseMatrixAction, covarianceAction, covarianceWeight,
    responseMatrixEntryCoefficient, Finset.mul_sum]
  ring

theorem responseMatrixAction_scalar_matrix (q C t A c) (Φ : (ι → ℝ) → ℝ) :
    responseMatrixAction q C (fun i j => t * A i j) c Φ =
      t * responseMatrixAction q C A c Φ := by
  simp [responseMatrixAction_entry_sum, Finset.mul_sum, mul_assoc]

variable {Z : Type*} [MeasurableSpace Z] (σ : Measure Z)

theorem responseMatrixAction_integrable (q C) (A : Z → ι → ι → ℝ)
    (hA : ∀ i j, Integrable (fun ζ => A ζ i j) σ)
    (c Φ) :
    Integrable (fun ζ => responseMatrixAction q C (A ζ) c Φ) σ := by
  simp [responseMatrixAction_entry_sum]
  fun_prop

end ResponseIntegral

section Separated
variable {Z α : Type*} [MeasurableSpace Z] [DecidableEq α]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def separatedMatrixCost (A : Z → ι → ι → ℝ) (ζ) := ∑ i, ∑ j, |A ζ i j|

theorem separatedMatrixCost_entry_le (A) (ζ : Z) (i j : ι) :
    |A ζ i j| ≤ separatedMatrixCost A ζ := by
  apply (Finset.single_le_sum (by simp) (Finset.mem_univ j)).trans
  exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg A ζ k l)
    (Finset.mem_univ i)

theorem separatedMatrix_entry_integrable (σ : Measure Z) (A)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (hcost : Integrable (separatedMatrixCost A) σ) (i j : ι) :
    Integrable (fun ζ => A ζ i j) σ := by
  apply hcost.mono' (by fun_prop)
  simp [separatedMatrixCost_entry_le]

/-- Actual separated representation of the symmetric matrix kernel on a
cardinality-r observation subset. -/
def separatedSubsetMatrix (σ : Measure Z) (r) (B : Z → α → Fin r → ℝ)
    (A : Z → ι → ι → ℝ) (S : Finset α) : ι → ι → ℝ :=
  fun i j => ∫ ζ, densitySeparatedSym r (B ζ) S * A ζ i j ∂σ

theorem separated_subset_entry_integrable (σ : Measure Z) (r)
    (B : Z → α → Fin r → ℝ) (hB : ∀ i l, Measurable fun ζ => B ζ i l)
    (hBbound : ∀ ζ i l, |B ζ i l| ≤ 1) (A)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (hcost : Integrable (separatedMatrixCost A) σ)
    (S) (hS : S.card = r) (i j : ι) :
    Integrable (fun ζ => densitySeparatedSym r (B ζ) S * A ζ i j) σ := by
  apply hcost.mono' (((by
    classical
    let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (show Fintype.card S = r by simp_all)).symm
    have he : (fun ζ => densitySeparatedSym r (B ζ) S) =
        fun ζ => (∑ τ : Equiv.Perm _, ∏ i, B ζ (e i) (τ i)) / r.factorial := by
      funext ζ
      exact densitySeparatedSym_eq_permutation_average r _ S e
    measurability : Measurable fun ζ => densitySeparatedSym r (B ζ) S)).mul (by fun_prop)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ζ
  change ‖densitySeparatedSym r _ S * A ζ i j‖ ≤ separatedMatrixCost A ζ
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_right
      (densitySeparatedSym_abs_le_one r _ S hS (by grind)) (abs_nonneg _)).trans (by simpa using (by
        apply (Finset.single_le_sum (by simp) (Finset.mem_univ j)).trans
        exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg A ζ k l)
          (Finset.mem_univ i)))

theorem densityPacketAction_mul_right (a b m r D f t) :
    densityPacketAction a b m r D (fun z ε => f z ε * t) = densityPacketAction a b m r D f * t := by
  have densityDerivativeAction_mul_right (f) : densityDerivativeAction r D (fun ε => f ε * t) = densityDerivativeAction r D f * t := by simp [densityDerivativeAction, Finset.sum_mul, mul_assoc]
  simp [densityPacketAction, densityDerivativeAction_mul_right, Finset.sum_mul, mul_assoc]

/-- The genuine iterated action of the density packet, representation
measure, and finite response covariance rule. -/
def highSeparatedPacketAction (σ : Measure Z) (a b m r D q C)
    (A : Z → ι → ι → ℝ) (c)
    (G : Z → ℝ → (Fin r → ℝ) → ℝ) (Φ) :=
  ∫ ζ, densityPacketAction a b m r D
    fun z ε => G ζ z ε * responseMatrixAction q C (A ζ) c Φ ∂σ

/-- The paper's local row formula for arbitrary positive separated
representations. All integrability needed to commute sums and integrals
is derived from the finite representation cost. -/
theorem highSeparatedPacketAction_row (σ a b)
    (ha : 0 < a) (hab : a < b) (m r D q) (hr : 1 ≤ r) (hD : 1 ≤ D)
    (S) (hSD : S.card ≤ D) (p)
    (B : Z → α → Fin r → ℝ) (hB : ∀ i l, Measurable fun ζ => B ζ i l)
    (hBbound : ∀ ζ i l, |B ζ i l| ≤ 1) (C A)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (hcost : Integrable (separatedMatrixCost A) σ) (c) (Φ : (ι → ℝ) → ℝ) :
    highSeparatedPacketAction σ a b m r D q C A c
      (fun ζ z ε => ∏ i ∈ S, localDensityReset a b r z ε p (B ζ) i) Φ =
      densityCountCoefficient a b m r S.card *
        ∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
          responseMatrixAction q C (separatedSubsetMatrix σ r B A U) c Φ := by
  have hInt U (hU : U ∈ S.powersetCard r) :
      Integrable (fun ζ => (∏ i ∈ U, p i) *
        (densitySeparatedSym r _ U * responseMatrixAction q C _ c Φ)) σ :=
    ((by
      simpa [responseMatrixAction_scalar_matrix] using responseMatrixAction_integrable σ q C
        _
        (separated_subset_entry_integrable σ r B hB hBbound A hA hcost U (by grind)) c Φ : Integrable (fun ζ => densitySeparatedSym r (B ζ) U * responseMatrixAction q C (A ζ) c Φ) σ)).const_mul _
  have he ζ : densityPacketAction a b m r D
      (fun z ε => (∏ i ∈ S, localDensityReset a b r z ε p (B ζ) i) *
        responseMatrixAction q C (A ζ) c Φ) =
      densityCountCoefficient a b m r S.card *
        ∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
          (densitySeparatedSym r (B ζ) U * responseMatrixAction q C (A ζ) c Φ) := by
    rw [densityPacketAction_mul_right,
      density_packet_product_exact S a b ha hab m r D hr hD hSD p _]
    simp [Finset.sum_mul, mul_assoc]
  unfold highSeparatedPacketAction
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ hInt]
  congr! with U hU
  rw [integral_const_mul, ← (by
    unfold separatedSubsetMatrix
    have responseMatrixAction_integral (A : Z → ι → ι → ℝ) (hA : ∀ i j, Integrable (fun ζ => A ζ i j) σ) : responseMatrixAction q C (fun i j => ∫ ζ, A ζ i j ∂σ) c Φ =
      ∫ ζ, responseMatrixAction q C (A ζ) c Φ ∂σ := by
      simp [responseMatrixAction_entry_sum]
      rw [integral_finset_sum Finset.univ (by fun_prop)]
      congr! with i
      rw [integral_finset_sum Finset.univ (by fun_prop)]
      simp [integral_mul_const]
    rw [responseMatrixAction_integral _
      (separated_subset_entry_integrable σ r B hB hBbound A hA hcost U (by grind))]
    simp [responseMatrixAction_scalar_matrix] : responseMatrixAction q C (separatedSubsetMatrix σ r B A U) c Φ =
    ∫ ζ, densitySeparatedSym r (B ζ) U * responseMatrixAction q C (A ζ) c Φ ∂σ)]

theorem highSeparatedPacketAction_count_selector (σ a b)
    (ha : 0 < a) (hab : a < b) (m r D q) (hr : 1 ≤ r) (hD : 1 ≤ D)
    (S) (hSD : S.card ≤ D) (hSm : S.card ≤ m) (hrS : r ≤ S.card) (p)
    (B : Z → α → Fin r → ℝ) (hB : ∀ i l, Measurable fun ζ => B ζ i l)
    (hBbound : ∀ ζ i l, |B ζ i l| ≤ 1) (C A)
    (hA : ∀ i j, Measurable fun ζ => A ζ i j)
    (hcost : Integrable (separatedMatrixCost A) σ) (c) (Φ : (ι → ℝ) → ℝ) :
    highSeparatedPacketAction σ a b m r D q C A c
      (fun ζ z ε => ∏ i ∈ S, localDensityReset a b r z ε p (B ζ) i) Φ =
      if S.card = r then ∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
        responseMatrixAction q C (separatedSubsetMatrix σ r B A U) c Φ else 0 := by
  rw [highSeparatedPacketAction_row σ a b ha hab m r D q hr hD S hSD p B hB hBbound C A hA hcost c Φ,
    densityCountCoefficient_exact a b ha hab m r S.card hr hrS hSm]
  simp

end Separated

end NearlyMinimax
