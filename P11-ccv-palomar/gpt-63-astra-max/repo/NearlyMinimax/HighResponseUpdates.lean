module

public import NearlyMinimax.LowSmoothness
public import NearlyMinimax.HighDensityUpdates

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Actual finite scalar extraction and signed covariance resets of the
high-smoothness local response operator. -/

open Polynomial

section
variable (a f V δ z : ℝ) (y : Fin 3)

/-- A ternary response on an affine regression line, as an actual polynomial. -/
def ternaryLinePolynomial : ℝ[X] :=
  C (ternaryMass a f V y) + monomial 1 (δ * ternaryMeanDerivative a f y) +
    monomial 2 (δ ^ 2 * ternaryVarianceDerivative a y)

theorem ternary_line_polynomial_eval :
    (ternaryLinePolynomial a f V δ y).eval z = ternaryMass a (f + z * δ) V y := by
  fin_cases y <;> simp [ternaryLinePolynomial, ternaryMass, ternaryMeanDerivative,
    ternaryVarianceDerivative, div_eq_mul_inv] <;> ring

theorem ternary_line_polynomial_natDegree :
    (ternaryLinePolynomial a f V δ y).natDegree ≤ 2 := by
  unfold ternaryLinePolynomial
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_monomial_le _).trans (by norm_num))
  · exact natDegree_monomial_le _

end

section
variable {q n : ℕ} (a V : ℝ) (f δ : Fin n → ℝ) (y : Fin n → Fin 3)

/-- Complete finite product likelihood on the same line. -/
def responseLinePolynomial : ℝ[X] := ∏ i, ternaryLinePolynomial a (f i) V (δ i) (y i)

theorem response_line_polynomial_eval
    (z : ℝ) :
    (responseLinePolynomial a V f δ y).eval z =
      ∏ i, ternaryMass a (f i + z * δ i) V (y i) := by
  simp only [responseLinePolynomial, eval_prod]
  simp only [ternary_line_polynomial_eval]

/-- Exact cardinal quadratic extraction of the genuine likelihood through
count q, including arbitrary offsets and incoming regression fields. -/
theorem response_line_rule_exact
    (hn : n ≤ q) :
    (∑ j : Fin (2 * q + 2), responseWeight j *
      ∏ i, ternaryMass a (f i + responseNode q j * δ i) V (y i)) =
      (responseLinePolynomial a V f δ y).coeff 2 := by
  simpa only [response_line_polynomial_eval] using response_rule_exact
    (responseLinePolynomial a V f δ y)
    (degree_le_natDegree.trans_lt (by
      have response_line_polynomial_natDegree :
          (responseLinePolynomial a V f δ y).natDegree ≤ 2 * n := by
        apply (natDegree_prod_le _ _).trans
        apply LE.le.trans_eq (Finset.sum_le_sum (fun i _ => ternary_line_polynomial_natDegree _ _ _ _ _))
        simp [mul_comm]
      exact_mod_cast (show (responseLinePolynomial a V f δ y).natDegree < 2 * q + 2 from
        response_line_polynomial_natDegree.trans_lt (by omega))))

/-- Formal quadratic coefficient equals half the genuine second directional
product derivative, so its heat contraction can be evaluated explicitly. -/
theorem response_line_quadratic_coefficient :
    2 * (responseLinePolynomial a V f δ y).coeff 2 =
      finiteProductSecond Finset.univ
        (fun i z => ternaryMass a (f i + z * δ i) V (y i))
        (fun i z => δ i * ternaryMeanDerivative a (f i + z * δ i) (y i))
        (fun i _ => (δ i) ^ 2 * ternaryMeanSecondDerivative a (y i)) 0 := by
  let Q := responseLinePolynomial a V f δ y
  let H := fun i z => ternaryMass a (f i + z * δ i) V (y i)
  let D := fun i z => δ i * ternaryMeanDerivative a (f i + z * δ i) (y i)
  let E : Fin n → ℝ → ℝ := fun i _ => (δ i) ^ 2 * ternaryMeanSecondDerivative a (y i)
  have hH (i : Fin n) (z : ℝ) : HasDerivAt (H i) (D i z) z := by
    have h := (ternary_hasDerivAt_mean a (f i + z * δ i) V (y i)).comp z
      (((hasDerivAt_id z).mul_const (δ i)).const_add (f i))
    exact h.congr_deriv (by dsimp [D]; ring)
  have hd : (fun z => Q.derivative.eval z) = finiteProductFirst Finset.univ H D := by
    funext z
    apply (Q.hasDerivAt z).unique
    simpa only [Q, response_line_polynomial_eval] using
      finite_product_hasDerivAt Finset.univ H D z (fun i _ => hH i z)
  have hsecond := finite_product_first_hasDerivAt Finset.univ H D E 0
    (fun i _ => hH i 0) (fun i _ => by
        have h := ((ternary_hasDerivAt_mean_derivative a (f i + 0 * δ i) (y i)).comp 0
          (((hasDerivAt_id 0).mul_const (δ i)).const_add (f i))).const_mul (δ i)
        exact h.congr_deriv (by dsimp [E]; ring))
  rw [← hd] at hsecond
  have he := (Q.derivative.hasDerivAt 0).unique hsecond
  change Q.derivative.derivative.eval 0 = finiteProductSecond Finset.univ H D E 0 at he
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative] at he
  grind

end

section
variable {q : ℕ} {H D E : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
  (hH : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt H (D z) z)
  (hD : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt D (E z) z) (hE : ∀ z ∈ Icc (0 : ℝ) 1, |E z| ≤ B)
include hB hH hD hE

/-- The real scalar cardinal action has the all-count quadratic derivative
bound; its affine part cancels exactly by the proved moments. -/
theorem response_scalar_action_abs_bound
    (hnodes : ∀ j : Fin (2 * q + 2), responseNode q j ∈ Icc (0 : ℝ) 1) :
    |∑ j : Fin (2 * q + 2), responseWeight j * H (responseNode q j)| ≤
      (∑ j : Fin (2 * q + 2), |responseWeight j|) * B := by
  have he : (∑ j : Fin (2 * q + 2), responseWeight j * H (responseNode q j)) =
      ∑ j : Fin (2 * q + 2), responseWeight j *
        (H (responseNode q j) - H 0 - responseNode q j * D 0) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, response_zero_mass, response_zero_mean]
    simp
  rw [he]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ j : Fin (2 * q + 2), |responseWeight j| * B := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      let z := responseNode q j
      have hz := hnodes j
      have affine_line_remainder_abs_bound : |H z - H 0 - z * D 0| ≤ B := by
        have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
        have hDdiff (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |D u - D 0| ≤ B := by
          have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun x hx => (hD x hx).hasDerivWithinAt)
            (fun x hx => by simpa only [Real.norm_eq_abs] using hE x hx)
            (convex_Icc (0 : ℝ) 1) hzero hu
          simp only [Real.norm_eq_abs, sub_zero] at h
          have huabs : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
          exact h.trans (mul_le_mul_of_nonneg_left huabs hB |>.trans_eq (mul_one B))
        let G := fun u => H u - H 0 - u * D 0
        have hG (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : HasDerivAt G (D u - D 0) u :=
          (((hH u hu).sub_const (H 0)).sub ((hasDerivAt_id u).mul_const (D 0))).congr_deriv (by ring)
        have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x hx => (hG x hx).hasDerivWithinAt)
          (fun x hx => by simpa only [Real.norm_eq_abs] using hDdiff x hx)
          (convex_Icc (0 : ℝ) 1) hzero hz
        have hzabs := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
        simp only [G, sub_zero, zero_mul, sub_self, Real.norm_eq_abs] at h
        nlinarith
      exact mul_le_mul_of_nonneg_left affine_line_remainder_abs_bound (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

end

section Covariance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (q : ℕ) (C : ℝ) (A : ι → ι → ℝ) (hC : C ≠ 0) (hA : ∀ i j, A i j = A j i)
  (c : ι → ℝ)

/-- Incoming coefficients are reset by the actual scalar mark and covariance atom. -/
def coefficientReset (v : ι → ℝ) (z : ℝ) : ι → ℝ :=
  fun i => (1 - z) * c i + z * v i

/-- The paper's B_A as a genuine finite signed action. -/
def responseMatrixAction
    (Φ : (ι → ℝ) → ℝ) : ℝ :=
  covarianceAction C A (fun v => ∑ j : Fin (2 * q + 2),
    responseWeight j * Φ (coefficientReset c v (responseNode q j)))

theorem responseMatrixAction_zero_mass :
    responseMatrixAction q C A c (fun _ => 1) = 0 := by
  simp [responseMatrixAction, response_zero_mass, covarianceAction]

include hC hA in
theorem covariance_displacement_second
    (k l : ι) :
    covarianceAction C A (fun v => (v k - c k) * (v l - c l)) = A k l := by
  have hf : (fun v : ι → ℝ => (v k - c k) * (v l - c l)) =
      (fun v => v k * v l + (-c l) * v k + (-c k) * v l + c k * c l * 1) := by
    funext v
    ring
  rw [hf, covarianceAction_add, covarianceAction_add, covarianceAction_add,
    covarianceAction_mul, covarianceAction_mul, covarianceAction_mul,
    (show covarianceAction C A (fun x => x k * x l) = A k l by
      rw [covariance_second_moment C A hC, hA l k]
      ring), covariance_zero_mean,
    covariance_zero_mean, covariance_zero_mass]
  ring

theorem responseNode_mem_unit (j : Fin (2 * q + 2)) :
    responseNode q j ∈ Icc (0 : ℝ) 1 := by
  have hden : (0 : ℝ) < (2 * q + 1 : ℕ) := by positivity
  constructor
  · exact div_nonneg (by positivity) hden.le
  · apply (div_le_one hden).mpr
    exact_mod_cast (show j.val ≤ 2 * q + 1 by omega)

end

omit [DecidableEq ι] in
theorem coefficientReset_mem_ball {C : ℝ} {c v : ι → ℝ} (z : ℝ)
    (hz : z ∈ Icc (0 : ℝ) 1)
    (hc : ∑ i, |c i| ≤ C⁻¹) (hv : ∑ i, |v i| ≤ C⁻¹) :
    (∑ i, |coefficientReset c v z i|) ≤ C⁻¹ := by
  calc
    _ ≤ ∑ i, ((1 - z) * |c i| + z * |v i|) := by
      apply Finset.sum_le_sum
      intro i _
      apply (abs_add_le _ _).trans_eq
      rw [abs_mul, abs_mul, abs_of_nonneg (by grind : 0 ≤ 1 - z), abs_of_nonneg hz.1]
    _ = (1 - z) * (∑ i, |c i|) + z * (∑ i, |v i|) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left hc (by grind)) (mul_le_mul_of_nonneg_left hv hz.1)
    _ = _ := by ring

section
variable (A : ι → ι → ℝ) {n : ℕ} (η : ℝ) (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ)

/-- The finite spatial polynomial frame is evaluated without any abstract
smoothness or response assumptions. -/
def spatialFrameCovariance
    (i l : Fin n) : ℝ := ∑ k, ∑ m, φ i k * φ l m * A k m

def coefficientRegression : Fin n → ℝ :=
  fun i => g i + η * w i * ∑ k, φ i k * c k

def coefficientDirection (v : ι → ℝ) : Fin n → ℝ :=
  fun i => η * w i * ∑ k, φ i k * (v k - c k)

end

omit [DecidableEq ι] in
theorem coefficientRegression_reset {n : ℕ} {η : ℝ} {g w : Fin n → ℝ}
    {φ : Fin n → ι → ℝ} {c v : ι → ℝ} {z : ℝ} :
    coefficientRegression η g w φ (coefficientReset c v z) =
      fun i => coefficientRegression η g w φ c i + z * coefficientDirection η w φ c v i := by
  funext i
  have hs : (∑ k, φ i k * coefficientReset c v z k) =
      (∑ k, φ i k * c k) + z * ((∑ k, φ i k * v k) - ∑ k, φ i k * c k) := by
    trans ∑ k, (φ i k * c k + z * (φ i k * v k - φ i k * c k))
    · apply Finset.sum_congr rfl
      intro k _
      dsimp [coefficientReset]
      ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [coefficientRegression, coefficientDirection, hs, mul_sub, Finset.sum_sub_distrib]
  ring

theorem covariance_direction_product {n : ℕ} {C η : ℝ} {A : ι → ι → ℝ}
    (hC : C ≠ 0) (hA : ∀ i j, A i j = A j i) {w : Fin n → ℝ}
    {φ : Fin n → ι → ℝ} {c : ι → ℝ} {i l : Fin n} :
    covarianceAction C A (fun v => coefficientDirection η w φ c v i *
      coefficientDirection η w φ c v l) = η ^ 2 * w i * w l * spatialFrameCovariance A φ i l := by
  have he : (fun v : ι → ℝ => coefficientDirection η w φ c v i * coefficientDirection η w φ c v l) =
      (fun v => η ^ 2 * w i * w l *
        ∑ k, ∑ m, (φ i k * φ l m) * ((v k - c k) * (v m - c m))) := by
    funext v
    simp only [coefficientDirection, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    grind
  rw [he, covarianceAction_mul, covarianceAction_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [covarianceAction_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [covarianceAction_mul, covariance_displacement_second C A hC hA]

variable {n : ℕ} (q : ℕ) (hn : n ≤ q) (C a V η : ℝ) (A : ι → ι → ℝ) (hC : C ≠ 0)
  (hA : ∀ i j, A i j = A j i) (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (c : ι → ℝ)
  (y : Fin n → Fin 3)

/-- Real response likelihood of a single local coefficient state. -/
def highResponseProduct : ℝ :=
  ∏ i, ternaryMass a (coefficientRegression η g w φ c i) V (y i)

include hn in
/-- The exact finite signed response operator is its directional Hessian
contraction through count q. This comes from actual cardinal evaluation. -/
theorem high_response_matrix_second :
    responseMatrixAction q C A c (fun c => highResponseProduct a V η g w φ c y) =
      (1 / 2 : ℝ) * covarianceAction C A (fun v =>
        finiteProductSecond Finset.univ
          (fun i z => ternaryMass a (coefficientRegression η g w φ c i +
            z * coefficientDirection η w φ c v i) V (y i))
          (fun i z => coefficientDirection η w φ c v i * ternaryMeanDerivative a
            (coefficientRegression η g w φ c i + z * coefficientDirection η w φ c v i) (y i))
          (fun i _ => (coefficientDirection η w φ c v i) ^ 2 * ternaryMeanSecondDerivative a (y i)) 0) := by
  rw [← covarianceAction_mul]
  apply congrArg (covarianceAction C A)
  funext v
  simp only [highResponseProduct, coefficientRegression_reset]
  rw [response_line_rule_exact a V _ _ y hn]
  have h := response_line_quadratic_coefficient a V
    (coefficientRegression η g w φ c) (coefficientDirection η w φ c v) y
  linarith

/-- The variance derivative before substituting a common variance. -/
def highResponseVarianceTerm
    (i : Fin n) : ℝ :=
  ternaryVarianceDerivative a (y i) * ∏ l ∈ (Finset.univ : Finset (Fin n)).erase i,
    ternaryMass a (coefficientRegression η g w φ c l) V (y l)

include hn hC hA in
/-- Spatial cardinal covariance cancels every off-diagonal product derivative.
This is the actual heat identity of the realized finite signed update. -/
theorem high_response_matrix_heat
    (d : Fin n → ℝ)
    (hdiag : ∀ i l, spatialFrameCovariance A φ i l = if i = l then d i else 0) :
    responseMatrixAction q C A c (fun c => highResponseProduct a V η g w φ c y) =
      η ^ 2 * ∑ i, (w i) ^ 2 * d i * highResponseVarianceTerm a V η g w φ c y i := by
  let f := coefficientRegression η g w φ c
  let δ := coefficientDirection η w φ c
  let p := fun i => ternaryMass a (f i) V (y i)
  let m := fun i => ternaryMeanDerivative a (f i) (y i)
  let e := fun i => ternaryMeanSecondDerivative a (y i)
  let S := fun v => ∑ i : Fin n,
    ((∑ l ∈ (Finset.univ : Finset (Fin n)).erase i,
      (∏ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase l, p k) *
        m l * m i * (δ v l * δ v i)) +
      (∏ l ∈ (Finset.univ : Finset (Fin n)).erase i, p l) * e i * (δ v i * δ v i))
  have hS (v : ι → ℝ) :
      finiteProductSecond Finset.univ
        (fun i z => ternaryMass a (f i + z * δ v i) V (y i))
        (fun i z => δ v i * ternaryMeanDerivative a (f i + z * δ v i) (y i))
        (fun i _ => (δ v i) ^ 2 * e i) 0 = S v := by
    simp only [finiteProductSecond, zero_mul, add_zero, S]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      dsimp [p, m]
      ring
    · dsimp [p]
      ring
  rw [high_response_matrix_second q hn C a V η A g w φ c y]
  change (1 / 2 : ℝ) * covarianceAction C A
    (fun v => finiteProductSecond Finset.univ
      (fun i z => ternaryMass a (f i + z * δ v i) V (y i))
      (fun i z => δ v i * ternaryMeanDerivative a (f i + z * δ v i) (y i))
      (fun i _ => (δ v i) ^ 2 * e i) 0) = _
  simp_rw [hS]
  unfold S
  rw [covarianceAction_sum]
  have he (i : Fin n) : covarianceAction C A
      (fun v => (∑ l ∈ (Finset.univ : Finset (Fin n)).erase i,
        (∏ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase l, p k) *
          m l * m i * (δ v l * δ v i)) +
        (∏ l ∈ (Finset.univ : Finset (Fin n)).erase i, p l) * e i * (δ v i * δ v i)) =
      2 * η ^ 2 * (w i) ^ 2 * d i * highResponseVarianceTerm a V η g w φ c y i := by
    rw [covarianceAction_add, covarianceAction_sum]
    rw [Finset.sum_eq_zero (fun l hl => by
      rw [covarianceAction_mul, covariance_direction_product hC hA,
        hdiag l i, ite_eq_right (Finset.ne_of_mem_erase hl), mul_zero, mul_zero]), zero_add, covarianceAction_mul,
      covariance_direction_product hC hA, hdiag i i, ite_eq_left rfl]
    dsimp [e, highResponseVarianceTerm]
    rw [ternary_heat_identity]
    dsimp [p, f]
    ring
  simp_rw [he]
  rw [Finset.mul_sum, Finset.mul_sum]
  ring

/-- Matrix-response bound at every count, derived from legal frame resets
and the actual ternary product derivatives. -/
theorem high_response_matrix_all_count_bound (hn : 1 ≤ n)
    {C a V η ρ : ℝ} (hC : 0 < C) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hηρ : η ≤ ρ / 2) {A : ι → ι → ℝ} {g w : Fin n → ℝ}
    {φ : Fin n → ι → ℝ} {c : ι → ℝ} (y : Fin n → Fin 3)
    (hc : ∑ k, |c k| ≤ C⁻¹) (hg : ∀ i, |g i| ≤ ρ / 2)
    (hw : ∀ i, |w i| ≤ 1)
    (hφ : ∀ v : ι → ℝ, (∑ k, |v k|) ≤ C⁻¹ → ∀ i, |∑ k, φ i k * v k| ≤ 1)
    (hp : ∀ f : ℝ, |f| ≤ ρ → ∀ u, 0 ≤ ternaryMass a f V u) :
    |responseMatrixAction q C A c (fun c => highResponseProduct a V η g w φ c y)| ≤
      (2 * C ^ 2 * ∑ k, ∑ l, |A k l|) *
        ((∑ j : Fin (2 * q + 2), |responseWeight j|) *
          (4 * (((2 * ρ + a) / a ^ 2) ^ 2 + 2 / a ^ 2) * n ^ 2 * η ^ 2)) := by
  unfold responseMatrixAction
  apply covarianceAction_abs_le
  intro k l s t
  let v := covarianceAtom C k l s t
  have hv := covarianceAtom_mem_ball C hC k l s t
  let f := coefficientRegression η g w φ c
  let δ := coefficientDirection η w φ c v
  have hr (z : ℝ) : coefficientRegression η g w φ (coefficientReset c v z) =
      fun i => f i + z * δ i := coefficientRegression_reset
  have hδ (i : Fin n) : |δ i| ≤ 2 * η := by
    have hprof : |∑ k, φ i k * (v k - c k)| ≤ 2 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact (abs_sub _ _).trans (by linarith [hφ v hv i, hφ c hc i])
    have hm : |η * w i| ≤ η := by
      rw [abs_mul, abs_of_nonneg hη]
      bound
    change |η * w i * (∑ k, φ i k * (v k - c k))| ≤ 2 * η
    rw [abs_mul]
    exact (mul_le_mul hm hprof (abs_nonneg _) hη).trans_eq (by ring)
  have hf (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (i : Fin n) : |f i + z * δ i| ≤ ρ := by
    have hi := congrFun (hr z) i
    rw [← hi]
    have hball := coefficientReset_mem_ball z hz hc hv
    have hprof := hφ _ hball i
    change |g i + η * w i * (∑ k, φ i k * coefficientReset c v z k)| ≤ ρ
    have hpterm : |η * w i * (∑ k, φ i k * coefficientReset c v z k)| ≤ η := by
      rw [abs_mul]
      refine (mul_le_mul ?_ hprof (abs_nonneg _) hη).trans_eq (mul_one η)
      rw [abs_mul, abs_of_nonneg hη]
      exact (mul_le_mul_of_nonneg_left (hw i) hη).trans_eq (mul_one η)
    grind
  have he : (∑ j : Fin (2 * q + 2), responseWeight j *
      highResponseProduct a V η g w φ (coefficientReset c v (responseNode q j)) y) =
      ∑ j : Fin (2 * q + 2), responseWeight j *
        ∏ i, ternaryMass a (f i + responseNode q j * δ i) V (y i) := by
    simp only [highResponseProduct, hr]
  rw [he]
  have hp := fun z hz i u => hp _ (hf z hz i) u
  let H := fun i z => ternaryMass a (f i + z * δ i) V (y i)
  let D := fun i z => δ i * ternaryMeanDerivative a (f i + z * δ i) (y i)
  let E : Fin n → ℝ → ℝ := fun i _ => (δ i) ^ 2 * ternaryMeanSecondDerivative a (y i)
  let A := (2 * ρ + a) / a ^ 2
  let S := 2 / a ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hH (i : Fin n) (z : ℝ) : HasDerivAt (H i) (D i z) z := by
    have h := (ternary_hasDerivAt_mean a (f i + z * δ i) V (y i)).comp z
      (((hasDerivAt_id z).mul_const (δ i)).const_add (f i))
    exact h.congr_deriv (by dsimp [D]; ring)
  have hEbound (z : ℝ) (i : Fin n) : |E i z| ≤ 4 * η ^ 2 * S := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h := mul_le_mul (by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hδ i) 2) (ternary_mean_second_derivative_abs_bound ha (y := y i))
      (abs_nonneg _) (by positivity : 0 ≤ (2 * η) ^ 2)
    simpa only [S] using h.trans_eq (by ring)
  apply response_scalar_action_abs_bound (by positivity)
    (fun z hz => finite_product_hasDerivAt Finset.univ H D z (fun i _ => hH i z))
    (fun z hz => finite_product_first_hasDerivAt Finset.univ H D E z
      (fun i _ => hH i z) (fun i _ => by
          have h := ((ternary_hasDerivAt_mean_derivative a (f i + z * δ i) (y i)).comp z
            (((hasDerivAt_id z).mul_const (δ i)).const_add (f i))).const_mul (δ i)
          exact h.congr_deriv (by dsimp [E]; ring))) _ (responseNode_mem_unit q)
  intro z hz
  have h := finite_product_second_abs_bound Finset.univ H D E z (B1 := 2 * η * A)
    (by positivity) (by positivity) (fun i _ => by
        rw [abs_of_nonneg (hp z hz i (y i))]
        exact ternary_mass_le_one ha.ne' (hp z hz i))
    (fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (hδ i) (@ternary_mean_derivative_abs_bound a _ ρ ha hρ (hf z hz i) (y i))
          (abs_nonneg _) (by positivity)) (fun i _ => hEbound z i)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  apply h.trans
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : 0 ≤ (n : ℝ) ^ 2 - n := by nlinarith
  have hmore := mul_nonneg hnn (mul_nonneg (sq_nonneg η) hS)
  linarith

end Covariance
end

section
/-! The local row identity for arbitrary finite positive separated
representations, derived from the genuine density and response marks. -/

section ResponseIntegral
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fixed coefficients of the response action as a linear map of A. -/
def responseMatrixEntryCoefficient (q : ℕ) (C : ℝ) (c : ι → ℝ)
    (Φ : (ι → ℝ) → ℝ) (i j : ι) : ℝ :=
  ∑ s : Bool, ∑ t : Bool, (C ^ 2 / 2 * fairSign s * fairSign t) *
    ∑ h : Fin (2 * q + 2), responseWeight h *
      Φ (coefficientReset c (covarianceAtom C i j s t) (responseNode q h))

section
variable (q : ℕ) (C t : ℝ) (A : ι → ι → ℝ) (c : ι → ℝ) (Φ : (ι → ℝ) → ℝ)

theorem responseMatrixAction_entry_sum :
    responseMatrixAction q C A c Φ =
      ∑ i, ∑ j, A i j * responseMatrixEntryCoefficient q C c Φ i j := by
  simp only [responseMatrixAction, covarianceAction, covarianceWeight,
    responseMatrixEntryCoefficient, Finset.mul_sum]
  ring

theorem responseMatrixAction_scalar_matrix :
    responseMatrixAction q C (fun i j => t * A i j) c Φ =
      t * responseMatrixAction q C A c Φ := by
  simp only [responseMatrixAction_entry_sum, Finset.mul_sum, mul_assoc]

end

variable {Z : Type*} [MeasurableSpace Z] (σ : Measure Z)

variable (q : ℕ) (C : ℝ) {A : Z → ι → ι → ℝ} (hA : ∀ i j, Integrable (fun ζ => A ζ i j) σ)
  (c : ι → ℝ) (Φ : (ι → ℝ) → ℝ)
include hA

theorem responseMatrixAction_integrable :
    Integrable (fun ζ => responseMatrixAction q C (A ζ) c Φ) σ := by
  simp only [responseMatrixAction_entry_sum]
  exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _
    (fun j _ => (hA i j).mul_const _))

/-- The actual fixed-atom response rule commutes with the positive
representation integral by its proved matrix linearity. -/
theorem responseMatrixAction_integral :
    responseMatrixAction q C (fun i j => ∫ ζ, A ζ i j ∂σ) c Φ =
      ∫ ζ, responseMatrixAction q C (A ζ) c Φ ∂σ := by
  simp only [responseMatrixAction_entry_sum]
  rw [integral_finset_sum Finset.univ (fun i _ => integrable_finset_sum _
    (fun j _ => (hA i j).mul_const _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum Finset.univ (fun j _ => (hA i j).mul_const _)]
  simp only [integral_mul_const]

end ResponseIntegral

section Separated
variable {Z α : Type*} [MeasurableSpace Z] [DecidableEq α]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (σ : Measure Z) (A : Z → ι → ι → ℝ) (ζ : Z)

def separatedMatrixCost : ℝ := ∑ i, ∑ j, |A ζ i j|

theorem separatedMatrixCost_entry_le {i j : ι} :
    |A ζ i j| ≤ separatedMatrixCost A ζ := by
  apply (Finset.single_le_sum (fun k _ => abs_nonneg (A ζ i k)) (Finset.mem_univ j)).trans
  exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => abs_nonneg (A ζ k l)))
    (Finset.mem_univ i)

theorem separatedMatrix_entry_integrable
    (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
    (hcost : Integrable (separatedMatrixCost A) σ) (i j : ι) :
    Integrable (fun ζ => A ζ i j) σ := by
  apply hcost.mono' (hA i j).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ζ => by
    simpa only [Real.norm_eq_abs] using separatedMatrixCost_entry_le A ζ)

end

section
variable (a b : ℝ) (m : ℕ) (σ : Measure Z) {r D : ℕ} (B : Z → α → Fin r → ℝ)
  (hB : ∀ i l, Measurable (fun ζ => B ζ i l)) (hBbound : ∀ ζ i l, |B ζ i l| ≤ 1)
  (A : Z → ι → ι → ℝ) (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ) (S : Finset α) (hS : S.card = r) (q : ℕ)
  (C : ℝ) (c : ι → ℝ) (Φ : (ι → ℝ) → ℝ)

/-- Actual separated representation of the symmetric matrix kernel on a
cardinality-r observation subset. -/
def separatedSubsetMatrix : ι → ι → ℝ :=
  fun i j => ∫ ζ, densitySeparatedSym (B ζ) S * A ζ i j ∂σ

include hB hBbound hA hcost hS

theorem separated_subset_entry_integrable
    (i j : ι) :
    Integrable (fun ζ => densitySeparatedSym (B ζ) S * A ζ i j) σ := by
  have densitySeparatedSym_measurable :
      Measurable (fun ζ => densitySeparatedSym (B ζ) S) := by
    classical
    let e := (Fintype.equivFinOfCardEq (show Fintype.card S = r by simpa using hS)).symm
    have he : (fun ζ => densitySeparatedSym (B ζ) S) =
        (fun ζ => (∑ τ : Equiv.Perm (Fin r), ∏ i, B ζ (e i) (τ i)) / (r.factorial : ℝ)) := by
      funext ζ
      exact densitySeparatedSym_eq_permutation_average e
    measurability
  apply hcost.mono' (densitySeparatedSym_measurable.mul (hA i j)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ζ
  change ‖densitySeparatedSym (B ζ) S * A ζ i j‖ ≤ separatedMatrixCost A ζ
  rw [Real.norm_eq_abs, abs_mul]
  let B' := B ζ
  have densitySeparatedSym_abs_le_one : |densitySeparatedSym B' S| ≤ 1 := by
    classical
    let e := (Fintype.equivFinOfCardEq (show Fintype.card S = r by simpa)).symm
    rw [densitySeparatedSym_eq_permutation_average e, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < r.factorial)]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mpr
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (fun i _ l => hBbound ζ i l) (e i)
          (e i).2
          (σ i))).trans_eq
          (by simp)
      _ = _ := by simp [Fintype.card_perm]
  apply le_trans (mul_le_mul_of_nonneg_right
    densitySeparatedSym_abs_le_one (abs_nonneg _))
  simpa using separatedMatrixCost_entry_le A ζ

omit hB hBbound hA hcost hS

theorem densityDerivativeAction_mul_right (f : (Fin r → ℝ) → ℝ) (t : ℝ) :
    densityDerivativeAction D (fun ε => f ε * t) = densityDerivativeAction D f * t := by
  simp only [densityDerivativeAction, Finset.sum_mul, mul_assoc]

theorem densityPacketAction_mul_right (f : ℝ → (Fin r → ℝ) → ℝ) (t : ℝ) :
    densityPacketAction a b m D (fun z ε => f z ε * t) = densityPacketAction a b m D f * t := by
  simp only [densityPacketAction, densityDerivativeAction_mul_right, Finset.sum_mul, mul_assoc]

theorem densityPacketAction_zero :
    @densityPacketAction a b m r D (fun _ _ => 0) = 0 := by
  simp [densityPacketAction, densityDerivativeAction]

/-- The genuine iterated action of the density packet, representation
measure, and finite response covariance rule. -/
def highSeparatedPacketAction (a b : ℝ) (m r D q : ℕ) (C : ℝ)
    (A : Z → ι → ι → ℝ) (c : ι → ℝ)
    (G : Z → ℝ → (Fin r → ℝ) → ℝ) (Φ : (ι → ℝ) → ℝ) : ℝ :=
  ∫ ζ, densityPacketAction a b m D
    (fun z ε => G ζ z ε * responseMatrixAction q C (A ζ) c Φ) ∂σ

include hB hBbound hA hcost hS

theorem separated_subset_response_integrable :
    Integrable (fun ζ => densitySeparatedSym (B ζ) S * responseMatrixAction q C (A ζ) c Φ) σ := by
  simpa only [responseMatrixAction_scalar_matrix] using responseMatrixAction_integrable σ q C
      (separated_subset_entry_integrable σ B hB hBbound A hA hcost S hS) c Φ

end

variable {σ : Measure Z} {a b : ℝ} (ha : 0 < a) (hab : a < b) (m r D q : ℕ) (hr : 1 ≤ r)
  (hD : 1 ≤ D) (S : Finset α) (hSD : S.card ≤ D) (hSm : S.card ≤ m) (hrS : r ≤ S.card)
  (p : α → ℝ) {B : Z → α → Fin r → ℝ} (hB : ∀ i l, Measurable (fun ζ => B ζ i l))
  (hBbound : ∀ ζ i l, |B ζ i l| ≤ 1) (C : ℝ) {A : Z → ι → ι → ℝ}
  (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ) (c : ι → ℝ) (Φ : (ι → ℝ) → ℝ)
include ha hab hr hD hSD hB hBbound hA hcost

/-- The paper's local row formula for arbitrary positive separated
representations. All integrability needed to commute sums and integrals
is derived from the finite representation cost. -/
theorem highSeparatedPacketAction_row :
    highSeparatedPacketAction σ a b m r D q C A c
      (fun ζ z ε => ∏ i ∈ S, localDensityReset a b z ε p (B ζ) i) Φ =
      densityCountCoefficient a b m r S.card *
        ∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
          responseMatrixAction q C (separatedSubsetMatrix σ B A U) c Φ := by
  have hInt (U : Finset α) (hU : U ∈ S.powersetCard r) :
      Integrable (fun ζ => (∏ i ∈ U, p i) *
        (densitySeparatedSym (B ζ) U * responseMatrixAction q C (A ζ) c Φ)) σ :=
    (separated_subset_response_integrable σ B hB hBbound A hA hcost U
      (Finset.mem_powersetCard.mp hU).2 q C c Φ).const_mul _
  have he (ζ : Z) : densityPacketAction a b m D
      (fun z ε => (∏ i ∈ S, localDensityReset a b z ε p (B ζ) i) *
        responseMatrixAction q C (A ζ) c Φ) =
      densityCountCoefficient a b m r S.card *
        ∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
          (densitySeparatedSym (B ζ) U * responseMatrixAction q C (A ζ) c Φ) := by
    rw [densityPacketAction_mul_right,
      density_packet_product_exact S a b ha hab D hr hD hSD p]
    simp only [Finset.sum_mul, mul_assoc]
  unfold highSeparatedPacketAction
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ hInt]
  apply congrArg (fun t => densityCountCoefficient a b m r S.card * t)
  apply Finset.sum_congr rfl
  intro U hU
  have separatedSubsetMatrix_response :
      responseMatrixAction q C (separatedSubsetMatrix σ B A U) c Φ =
        ∫ ζ, densitySeparatedSym (B ζ) U * responseMatrixAction q C (A ζ) c Φ ∂σ := by
    unfold separatedSubsetMatrix
    rw [responseMatrixAction_integral σ q C
      (separated_subset_entry_integrable σ B hB hBbound A hA hcost U (Finset.mem_powersetCard.mp hU).2)]
    simp only [responseMatrixAction_scalar_matrix]
  rw [integral_const_mul, ← separatedSubsetMatrix_response]

include hSm hrS

theorem highSeparatedPacketAction_count_selector :
    highSeparatedPacketAction σ a b m r D q C A c
      (fun ζ z ε => ∏ i ∈ S, localDensityReset a b z ε p (B ζ) i) Φ =
      if S.card = r then ∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
        responseMatrixAction q C (separatedSubsetMatrix σ B A U) c Φ else 0 := by
  rw [highSeparatedPacketAction_row ha hab m r D q hr hD S hSD p hB hBbound C hA hcost c Φ,
    densityCountCoefficient_exact a b ha hab m hr hrS hSm]
  simp

end Separated
end

end NearlyMinimax
