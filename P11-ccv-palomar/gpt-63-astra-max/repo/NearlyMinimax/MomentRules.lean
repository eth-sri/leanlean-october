module

public import Mathlib

@[expose] public section

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace NearlyMinimax

section
/-!
# Finite moment rules

The finite signed rules below are represented by their finite weighted-sum action.
This retains coincident atoms (so the sum of absolute weights is an upper bound on
measure total variation). Polynomial degree bounds count the number of distinct
nodes, and no interpolation property is assumed as a hypothesis.
-/

open Polynomial Finset

section Cardinal

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

variable {s : Finset ι} {v : ι → F} (hv : Set.InjOn v s) (P : F[X])
  (hP : P.degree < s.card) (a : ℕ) (x : F)
include hv hP

/-- Coefficients of cardinal polynomials extract that coefficient exactly. -/
theorem cardinal_coefficient_exact :
    (∑ i ∈ s, (Lagrange.basis s v i).coeff a * P.eval (v i)) = P.coeff a := by
  have h := congrArg (fun p : F[X] => p.coeff a) (Lagrange.eq_interpolate hv hP)
  simp only [Lagrange.interpolate_apply, finset_sum_coeff, coeff_C_mul] at h
  grind

/-- Differentiating cardinal interpolation gives the finite derivative rule. -/
theorem cardinal_derivative_exact :
    (∑ i ∈ s, (Lagrange.basis s v i).derivative.eval x * P.eval (v i)) =
      P.derivative.eval x := by
  have h := congrArg (fun p : F[X] => p.derivative.eval x)
    (Lagrange.eq_interpolate hv hP)
  simp only [Lagrange.interpolate_apply, derivative_sum, derivative_C_mul,
    eval_finset_sum, eval_mul, eval_C] at h
  grind

omit hv hP in
/-- The exterior cardinal weight has the product formula in Lemma 3(a). -/
theorem cardinal_weight_at_zero (i : ι) :
    (Lagrange.basis s v i).eval 0 = ∏ j ∈ s.erase i, v j / (v j - v i) := by
  simp only [Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul,
    eval_C, eval_sub, eval_X, zero_sub]
  grind

/-- The explicit exterior product rule reproduces every polynomial in its degree range. -/
theorem exterior_product_rule_exact :
    (∑ i ∈ s, (∏ j ∈ s.erase i, v j / (v j - v i)) * P.eval (v i)) = P.eval 0 := by
  have cardinal_evaluation_exact :
      (∑ i ∈ s, (Lagrange.basis s v i).eval 0 * P.eval (v i)) = P.eval 0 := by
    simpa only [Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C,
      mul_comm] using (congrArg (fun p : F[X] => p.eval 0) (Lagrange.eq_interpolate hv hP)).symm
  simpa only [cardinal_weight_at_zero] using cardinal_evaluation_exact

omit hP

/-- The coefficient rule has Kronecker monomial moments. -/
theorem cardinal_coefficient_monomial {b : ℕ} (hb : b < s.card) :
    (∑ i ∈ s, (Lagrange.basis s v i).coeff a * (v i) ^ b) =
      if b = a then 1 else 0 := by
  simpa [coeff_X_pow, eq_comm] using cardinal_coefficient_exact hv (X ^ b) (by
      simp [*]) a

end Cardinal

section
variable (b : Bool) (q : ℕ) (j : Fin (2 * q + 2))

/-- The fixed scalar-response nodes from Lemma 3(c). -/
def responseNode : ℝ :=
  (j.val : ℝ) / (2 * q + 1 : ℕ)

theorem responseNode_injective : Function.Injective (responseNode q) := by
  intro i j hij
  have hn : (2 * q + 1 : ℝ) ≠ 0 := by positivity
  have h : (i.val : ℝ) = j.val := by
    apply (div_left_inj' hn).mp
    simpa [responseNode] using hij
  exact Fin.ext (by exact_mod_cast h)

variable {q}

/-- The scalar-response extraction weights. -/
def responseWeight : ℝ :=
  (Lagrange.basis Finset.univ (responseNode q) j).coeff 2

/-- The paper's fixed rule extracts the quadratic coefficient, including zero mass and mean. -/
theorem response_rule_moments (a : ℕ) (ha : a ≤ 2 * q + 1) :
    (∑ j : Fin (2 * q + 2), responseWeight j * (responseNode q j) ^ a) =
      if a = 2 then 1 else 0 := cardinal_coefficient_monomial
    (responseNode_injective q).injOn 2 (by simpa using (show a < 2 * q + 2 by omega))

/-- Exactness of the fixed quadratic-extraction rule on every polynomial of the stated degree. -/
theorem response_rule_exact (P : ℝ[X]) (hP : P.degree < 2 * q + 2) :
    (∑ j : Fin (2 * q + 2), responseWeight j * P.eval (responseNode q j)) =
      P.coeff 2 := cardinal_coefficient_exact
    (responseNode_injective q).injOn P (by simpa using hP) 2

/-- The fixed response rule has zero total mass. -/
theorem response_zero_mass :
    (∑ j : Fin (2 * q + 2), responseWeight j) = 0 := by
  simpa using response_rule_moments 0 (by omega)

/-- The fixed response rule has zero first moment. -/
theorem response_zero_mean :
    (∑ j : Fin (2 * q + 2), responseWeight j * responseNode q j) = 0 := by
  simpa using response_rule_moments 1 (by omega)

/-- When at least three nodes are present, the second moment is one. -/
theorem response_second_moment (hq : 1 ≤ q) :
    (∑ j : Fin (2 * q + 2), responseWeight j * responseNode q j ^ 2) = 1 := by
  simpa using response_rule_moments 2 (by omega)

/-- A fair sign, represented on the two-point Boolean space. -/
def fairSign : ℝ := if b then 1 else -1

@[simp] theorem fairSign_abs : |fairSign b| = 1 := by cases b <;> norm_num [fairSign]

end

private theorem finite_sum_abs_bound {κ : Type*} [Fintype κ] {g b : κ → ℝ}
    (h : ∀ k, |g k| ≤ b k) : |∑ k, g k| ≤ ∑ k, b k := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun k hk => h k))

section Covariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} (S : Finset κ) (C B a x y : ℝ) (A : ι → ι → ℝ) (f : (ι → ℝ) → ℝ)
  (i j : ι) (s t : Bool)

/-- Fixed atoms of the covariance rule. They do not depend on the matrix. -/
def covarianceAtom : ι → ℝ :=
  fun k => (fairSign s * (if i = k then 1 else 0) +
    fairSign t * (if j = k then 1 else 0)) / (2 * C)

/-- The factor `1/4` from fair sign averaging is included in the weight. -/
def covarianceWeight : ℝ :=
  C ^ 2 / 2 * A i j * fairSign s * fairSign t

/-- The finite signed covariance kernel evaluated against a function. -/
def covarianceAction : ℝ :=
  ∑ i, ∑ j, ∑ s : Bool, ∑ t : Bool,
    covarianceWeight C A i j s t * f (covarianceAtom C i j s t)

private theorem sign_mass :
    (∑ s : Bool, ∑ t : Bool, C ^ 2 / 2 * a * fairSign s * fairSign t) = 0 := by
  simp [fairSign]

private theorem sign_mean :
    (∑ s : Bool, ∑ t : Bool,
      (C ^ 2 / 2 * a * fairSign s * fairSign t) *
        ((fairSign s * x + fairSign t * y) / (2 * C))) = 0 := by
  simp [fairSign]
  ring

private theorem sign_second {u v : ℝ} (hC : C ≠ 0) :
    (∑ s : Bool, ∑ t : Bool,
      (C ^ 2 / 2 * a * fairSign s * fairSign t) *
        (((fairSign s * x + fairSign t * y) / (2 * C)) *
          ((fairSign s * u + fairSign t * v) / (2 * C)))) =
      a / 2 * (x * v + y * u) := by
  simp only [Fintype.sum_bool, fairSign, Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

/-- The action is additive in the test function. -/
theorem covarianceAction_add (g : (ι → ℝ) → ℝ) :
    covarianceAction C A (fun x => f x + g x) =
      covarianceAction C A f + covarianceAction C A g := by
  simp only [covarianceAction, mul_add, Finset.sum_add_distrib]

/-- The action is homogeneous in the test function. -/
theorem covarianceAction_mul :
    covarianceAction C A (fun x => a * f x) = a * covarianceAction C A f := by
  simp only [covarianceAction, mul_left_comm, Finset.mul_sum]

/-- The action commutes with a finite sum of test functions. -/
theorem covarianceAction_sum
    (f : κ → (ι → ℝ) → ℝ) :
    covarianceAction C A (fun x => ∑ i ∈ S, f i x) =
      ∑ i ∈ S, covarianceAction C A (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [covarianceAction]
  | @insert k S hk ih =>
      simp only [Finset.sum_insert hk]
      rw [covarianceAction_add, ih]

/-- The covariance rule annihilates constants. -/
theorem covariance_zero_mass :
    covarianceAction C A (fun _ => 1) = 0 := by
  simp only [covarianceAction, covarianceWeight, mul_one]
  simp_rw [sign_mass]
  simp

/-- The covariance rule annihilates each coordinate. -/
theorem covariance_zero_mean (k : ι) :
    covarianceAction C A (fun x => x k) = 0 := by
  simp only [covarianceAction, covarianceWeight, covarianceAtom]
  simp_rw [sign_mean]
  simp

/-- Without a symmetry assumption the second moment is the matrix's symmetric part. -/
theorem covariance_second_moment (hC : C ≠ 0) (k l : ι) :
    covarianceAction C A (fun x => x k * x l) = (A k l + A l k) / 2 := by
  simp only [covarianceAction, covarianceWeight, covarianceAtom]
  simp_rw [sign_second C _ _ _ hC]
  simp [mul_add, Finset.sum_add_distrib, mul_ite]
  ring

/-- Each atom lies in the coefficient ball of radius `1/C`. -/
theorem covarianceAtom_mem_ball (hC : 0 < C) (i j : ι) (s t : Bool) :
    (∑ k, |covarianceAtom C i j s t k|) ≤ C⁻¹ := by
  have hden : 0 < 2 * C := by positivity
  calc
    _ ≤
        ∑ k, (|(fairSign s * (if i = k then 1 else 0))| +
          |(fairSign t * (if j = k then 1 else 0))|) / (2 * C) := by
      apply Finset.sum_le_sum
      intro k hk
      dsimp [covarianceAtom]
      rw [abs_div, abs_of_pos hden]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (le_of_lt hden)
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp [apply_ite abs]
      field_simp
      ring

/-- The sum of absolute atom weights is the variation bound in the paper. -/
theorem covariance_weight_variation :
    (∑ i, ∑ j, ∑ s : Bool, ∑ t : Bool, |covarianceWeight C A i j s t|) =
      2 * C ^ 2 * ∑ i, ∑ j, |A i j| := by
  have hw (i j : ι) (s t : Bool) : |covarianceWeight C A i j s t| = C ^ 2 / 2 * |A i j| := by
    dsimp [covarianceWeight]
    rw [abs_mul, abs_mul, abs_mul, abs_div]
    simp
  simp_rw [hw]
  simp only [Fintype.sum_bool]
  trans ∑ i, ∑ j, 2 * C ^ 2 * |A i j|
  · ring
  simp only [Finset.mul_sum]

/-- The signed-rule action is bounded by the atom variation times a uniform bound. -/
theorem covarianceAction_abs_le
    (hf : ∀ i j s t, |f (covarianceAtom C i j s t)| ≤ B) :
    |covarianceAction C A f| ≤ (2 * C ^ 2 * ∑ i, ∑ j, |A i j|) * B := by
  have ht (i j : ι) (s t : Bool) :
      |covarianceWeight C A i j s t * f (covarianceAtom C i j s t)| ≤
        |covarianceWeight C A i j s t| * B := by
    rw [abs_mul]
    bound
  have h := finite_sum_abs_bound
    (fun (i : ι) => finite_sum_abs_bound (fun (j : ι) =>
      finite_sum_abs_bound (fun (s : Bool) => finite_sum_abs_bound (ht i j s))))
  simpa only [covarianceAction, ← Finset.sum_mul, covariance_weight_variation] using h

end Covariance
end

section
open Polynomial Finset

section
variable {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) (hx : 1 ≤ x)

/-- The nonnegative real inverse hyperbolic cosine on `[1,∞)`. -/
def exteriorTau : ℝ := Real.log (x + Real.sqrt (x ^ 2 - 1))

include hx

theorem cosh_exteriorTau : Real.cosh (exteriorTau x) = x := by
  have hs : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hsq := Real.sq_sqrt hs
  have hinv : (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) := by
    field_simp
    nlinarith
  rw [exteriorTau, Real.cosh_log (by positivity), hinv]
  ring

theorem exteriorTau_nonneg : 0 ≤ exteriorTau x := by
  apply Real.log_nonneg
  exact hx.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

omit hx
include ha hab

/-- The two forms of the paper's exterior exponent coincide. -/
theorem exteriorTau_sqrt_ratio :
    exteriorTau ((a + b) / (b - a)) =
      Real.log ((Real.sqrt b + Real.sqrt a) / (Real.sqrt b - Real.sqrt a)) := by
  have hb := ha.trans hab
  have hsa := Real.sqrt_pos.mpr ha
  have hsb := Real.sqrt_pos.mpr hb
  have hba : b - a ≠ 0 := by linarith
  have hroot : Real.sqrt (((a + b) / (b - a)) ^ 2 - 1) =
      2 * Real.sqrt a * Real.sqrt b / (b - a) := by
    have hr : 0 ≤ 2 * Real.sqrt a * Real.sqrt b / (b - a) := by positivity
    rw [← Real.sqrt_sq hr]
    congr 1
    rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt ha), Real.sq_sqrt (le_of_lt hb)]
    field_simp
    ring
  rw [exteriorTau, hroot]
  grind

/-- Exponential decay parameter corresponding to the paper's exponent. -/
theorem exp_neg_exteriorTau :
    Real.exp (-exteriorTau ((a + b) / (b - a))) =
      (Real.sqrt b - Real.sqrt a) / (Real.sqrt b + Real.sqrt a) := by
  have hslt := Real.sqrt_lt_sqrt (le_of_lt ha) hab
  rw [exteriorTau_sqrt_ratio ha hab, Real.exp_neg, Real.exp_log (by
      positivity), inv_div]

end

variable (a b : ℝ) (ha : 0 < a) (hab : a < b) (n : ℕ) (z : Fin (n + 1) → ℝ)
  (hz : ∀ i, 0 < z i) (hanti : StrictAnti z) (hn : 1 ≤ n) (i : Fin (n + 1))

/-- A Chebyshev polynomial has degree at most its nonnegative index. -/
theorem chebyshev_natDegree_le :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).natDegree ≤ n := by
  simp

/-- Reflection parity of the Chebyshev polynomials. -/
theorem chebyshev_eval_neg (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (-x) =
      (-1 : ℝ) ^ n * (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x := by
  simp

/-- The standard Chebyshev–Lobatto nodes, in decreasing order. -/
def lobattoNode : ℝ :=
  Real.cos ((i.val : ℝ) * Real.pi / n)

include hn

variable {n}

private theorem lobatto_angle_mem :
    (i.val : ℝ) * Real.pi / n ∈ Set.Icc 0 Real.pi := by
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
    nlinarith [Real.pi_pos]

theorem lobattoNode_strictAnti : StrictAnti (lobattoNode n) := by
  intro i j hij
  apply Real.strictAntiOn_cos (lobatto_angle_mem hn i) (lobatto_angle_mem hn j)
  apply div_lt_div_of_pos_right _ (by positivity : (0 : ℝ) < n)
  apply mul_lt_mul_of_pos_right _ Real.pi_pos
  exact_mod_cast hij

variable (n)

/-- The exterior nodes appearing in the finite moment rule. -/
def exteriorNode : ℝ :=
  (a + b) / 2 + ((b - a) / 2) * lobattoNode n i

include hab

variable {n}

theorem exteriorNode_strictAnti :
    StrictAnti (exteriorNode a b n) := by
  intro i j hij
  dsimp [exteriorNode]
  have h := mul_lt_mul_of_pos_left (lobattoNode_strictAnti hn hij)
    (by linarith : (0 : ℝ) < (b - a) / 2)
  linarith

omit hab hn

theorem exteriorNode_mem (hab : a ≤ b) {n : ℕ} {i : Fin (n + 1)} :
    exteriorNode a b n i ∈ Set.Icc a b := by
  dsimp [exteriorNode, lobattoNode]
  constructor <;> nlinarith [Real.cos_le_one ((i.val : ℝ) * Real.pi / n),
    Real.neg_one_le_cos ((i.val : ℝ) * Real.pi / n)]

/-- The explicit cardinal weights from the paper. -/
def exteriorWeight : ℝ :=
  ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
    exteriorNode a b n j / (exteriorNode a b n j - exteriorNode a b n i)

include hab hn

variable (n)

/-- Chebyshev–Lobatto exterior cardinal weights reproduce evaluation at zero through degree `n`. -/
theorem exterior_rule_exact
    {P : ℝ[X]} (hP : P.degree ≤ n) :
    (∑ i : Fin (n + 1), exteriorWeight a b i * P.eval (exteriorNode a b n i)) =
      P.eval 0 := by
  apply exterior_product_rule_exact
    (exteriorNode_strictAnti a b hab hn).injective.injOn
  simpa using hP.trans_lt (show (n : WithBot ℕ) < n + 1 by exact_mod_cast Nat.lt_succ_self n)

omit hab hn
include hz hanti

private theorem positive_decreasing_weight_sign :
    (∏ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, z j / (z j - z i)) =
      (-1 : ℝ) ^ (n - i.val) *
        |∏ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, z j / (z j - z i)| := by
  let S := (Finset.univ : Finset (Fin (n + 1))).erase i
  have hf (j : Fin (n + 1)) (hj : j ∈ S) :
      z j / (z j - z i) = (if i < j then (-1 : ℝ) else 1) * |z j / (z j - z i)| := by
    by_cases hij : i < j
    · rw [if_pos hij, abs_of_neg (div_neg_of_pos_of_neg (hz j)
        (sub_neg.mpr (hanti hij)))]
      ring
    · have hji' := lt_of_le_of_ne (le_of_not_gt hij) (Finset.mem_erase.mp hj).1
      rw [if_neg hij, abs_of_pos (div_pos (hz j) (sub_pos.mpr (hanti hji'))), one_mul]
  have hs : (∏ j ∈ S, if i < j then (-1 : ℝ) else 1) = (-1 : ℝ) ^ (n - i.val) := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    have hset : S.filter (fun j => i < j) = Finset.Ioi i := by
      ext j
      simp [S, Finset.mem_Ioi]
      omega
    simp [*]
  change (∏ j ∈ S, z j / (z j - z i)) = _
  rw [← hs, Finset.abs_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl hf

/-- The Chebyshev polynomial rescaled to the interval `[a,b]`. -/
def intervalChebyshev : ℝ[X] :=
  (Polynomial.Chebyshev.T ℝ (n : ℤ)).comp
    ((X - C ((a + b) / 2)) * C (((b - a) / 2)⁻¹))

omit hz hanti

include hab hn

variable {n}

theorem intervalChebyshev_at_node :
    (intervalChebyshev a b n).eval (exteriorNode a b n i) = (-1 : ℝ) ^ i.val := by
  have hba : b - a ≠ 0 := by linarith
  have hnorm : (exteriorNode a b n i - (a + b) / 2) * ((b - a) / 2)⁻¹ =
      lobattoNode n i := by
    dsimp [exteriorNode]
    field_simp [hba]
    ring
  simp only [intervalChebyshev, eval_comp, eval_mul, eval_sub, eval_X, eval_C, hnorm]
  rw [lobattoNode, Polynomial.Chebyshev.T_real_cos]
  simp only [Int.cast_natCast]
  field_simp
  simpa using Real.cos_nat_mul_pi_sub 0 i.val

include ha

variable {a b}

/-- The exact atom variation of the exterior finite rule, expressed through inverse cosh. -/
theorem exterior_rule_variation :
    (∑ i : Fin (n + 1), |exteriorWeight a b i|) =
      Real.cosh ((n : ℝ) * exteriorTau ((a + b) / (b - a))) := by
  have hratio : 1 ≤ (a + b) / (b - a) := by
    apply (le_div_iff₀ (by linarith : 0 < b - a)).mpr
    linarith
  have hnorm : (0 - (a + b) / 2) * ((b - a) / 2)⁻¹ = -((a + b) / (b - a)) := by
    field_simp
    ring
  have heval : (intervalChebyshev a b n).eval 0 =
      (-1 : ℝ) ^ n * Real.cosh ((n : ℝ) * exteriorTau ((a + b) / (b - a))) := by
    simp only [intervalChebyshev, eval_comp, eval_mul, eval_sub, eval_X, eval_C, hnorm]
    rw [chebyshev_eval_neg]
    congr 1
    trans (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval
      (Real.cosh (exteriorTau ((a + b) / (b - a))))
    · rw [cosh_exteriorTau _ hratio]
    simp
  have hexact := exterior_rule_exact a b hab n hn (P := intervalChebyshev a b n)
    (by
      apply Polynomial.degree_le_of_natDegree_le
      apply Polynomial.natDegree_comp_le.trans
      have hd : ((X - C ((a + b) / 2)) * C (((b - a) / 2)⁻¹) : ℝ[X]).natDegree ≤ 1 := by
        apply Polynomial.natDegree_mul_le.trans
        simp
      exact (Nat.mul_le_mul (chebyshev_natDegree_le n) hd).trans (by simp))
  have hnode : ∀ i : Fin (n + 1), exteriorWeight a b i *
      (intervalChebyshev a b n).eval (exteriorNode a b n i) =
        (-1 : ℝ) ^ n * |exteriorWeight a b i| := by
    intro i
    rw [intervalChebyshev_at_node a b hab hn i]
    have exterior_weight_sign :
        exteriorWeight a b i = (-1 : ℝ) ^ (n - i.val) * |exteriorWeight a b i| := by
      apply positive_decreasing_weight_sign
      · intro j
        exact ha.trans_le (exteriorNode_mem a b (le_of_lt hab)).1
      · exact exteriorNode_strictAnti a b hab hn
    nth_rw 1 [exterior_weight_sign]
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega : i.val ≤ n)]
  simp_rw [hnode] at hexact
  rw [← Finset.mul_sum, heval] at hexact
  exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)) hexact

/-- The exterior rule's variation has the exponential bound used in local packet costs. -/
theorem exterior_rule_variation_le_exp :
    (∑ i : Fin (n + 1), |exteriorWeight a b i|) ≤
      Real.exp ((n : ℝ) * exteriorTau ((a + b) / (b - a))) := by
  rw [exterior_rule_variation ha hab hn, Real.cosh_eq]
  have ht : 0 ≤ (n : ℝ) * exteriorTau ((a + b) / (b - a)) := mul_nonneg (Nat.cast_nonneg n) (exteriorTau_nonneg _
    (by
      apply (le_div_iff₀ (by linarith : 0 < b - a)).mpr
      linarith))
  have he := Real.exp_le_exp.mpr (show
      -((n : ℝ) * exteriorTau ((a + b) / (b - a))) ≤
      (n : ℝ) * exteriorTau ((a + b) / (b - a)) by linarith)
  linarith
end

section
/-! The odd Chebyshev–Lobatto derivative rule from the finite moment lemma. -/

open Polynomial Finset

variable (D : ℕ) (hD : 1 ≤ D) {ι : Type*} [DecidableEq ι] {S : Finset ι} {z : ι → ℝ}
  {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (P : ℝ[X]) (i : Fin ((2 * m + 1) + 1))

/-- The odd-order Chebyshev derivative-rule weights. -/
def lobattoDerivativeWeight : ℝ :=
  (Lagrange.basis Finset.univ (lobattoNode (2 * m + 1)) i).derivative.eval 0

include hn in
theorem lobattoNode_reflection {i : Fin (n + 1)} :
    lobattoNode n i.rev = -lobattoNode n i := by
  have hangle : ((i.rev.val : ℝ) * Real.pi / n) =
      Real.pi - (i.val : ℝ) * Real.pi / n := by
    simp only [Fin.val_rev]
    rw [show n + 1 - (i.val + 1) = n - i.val by omega, Nat.cast_sub (by omega)]
    push_cast
    field_simp
  unfold lobattoNode
  rw [hangle, Real.cos_pi_sub]

variable {i}

theorem odd_lobattoNode_ne_zero :
    lobattoNode (2 * m + 1) i ≠ 0 := by
  intro hz
  have hi : i.rev = i := (lobattoNode_strictAnti (by omega)).injective (by rw [lobattoNode_reflection (by omega), hz]; simp)
  grind

private theorem odd_lobatto_nodal_even :
    (Lagrange.nodal Finset.univ (lobattoNode (2 * m + 1))).comp (-X) =
      Lagrange.nodal Finset.univ (lobattoNode (2 * m + 1)) := by
  rw [Lagrange.nodal, Polynomial.prod_comp]
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  have hf (i : Fin ((2 * m + 1) + 1)) :
      -X - C (lobattoNode (2 * m + 1) i) =
        (-1) * (X - C (lobattoNode (2 * m + 1) i.rev)) := by
    rw [lobattoNode_reflection (by omega), map_neg]
    ring
  simp_rw [hf]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have heven : (-1 : ℝ[X]) ^ ((2 * m + 1) + 1) = 1 := by
    rw [show (2 * m + 1) + 1 = 2 * (m + 1) by omega, pow_mul]
    norm_num
  rw [heven, one_mul]
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => rfl)

private theorem odd_lobatto_nodal_derivative_zero :
    (Lagrange.nodal Finset.univ (lobattoNode (2 * m + 1))).derivative.eval 0 = 0 := by
  have h := congrArg (fun p : ℝ[X] => p.derivative.eval 0) (@odd_lobatto_nodal_even m)
  simp only [Polynomial.derivative_comp, Polynomial.derivative_neg, Polynomial.derivative_X,
    Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_comp,
    Polynomial.eval_X, neg_zero] at h
  linarith

private theorem cardinal_derivative_zero_formula
    {i : ι} (hi : i ∈ S) (hzi : z i ≠ 0)
    (hW : (Lagrange.nodal S z).derivative.eval 0 = 0) :
    (Lagrange.basis S z i).derivative.eval 0 =
      -(Lagrange.nodal S z).eval 0 * Lagrange.nodalWeight S z i / (z i) ^ 2 := by
  have h := congrArg (fun p : ℝ[X] => p.derivative.eval 0)
    (show Lagrange.basis S z i * (X - C (z i)) =
      C (Lagrange.nodalWeight S z i) * Lagrange.nodal S z by
      rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
  ← Lagrange.nodal_erase_eq_nodal_div hi, Lagrange.nodal_eq_mul_nodal_erase hi]
      ring)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, zero_sub, sub_zero,
    eval_one, mul_one, eval_zero, zero_mul, zero_add, hW, mul_zero] at h
  have he := Lagrange.eval_basis_not_at_node (v := z) (x := 0) hi (Ne.symm hzi)
  grind

private theorem decreasing_nodalWeight_sign {z : Fin (n + 1) → ℝ}
    (hz : StrictAnti z) {i : Fin (n + 1)} :
    Lagrange.nodalWeight Finset.univ z i =
      (-1 : ℝ) ^ i.val * |Lagrange.nodalWeight Finset.univ z i| := by
  let S := (Finset.univ : Finset (Fin (n + 1))).erase i
  have hf (j : Fin (n + 1)) (hj : j ∈ S) :
      (z i - z j)⁻¹ = (if j < i then (-1 : ℝ) else 1) * |(z i - z j)⁻¹| := by
    by_cases hlt : j < i
    · rw [if_pos hlt, abs_of_neg (inv_lt_zero.mpr (sub_neg.mpr (hz hlt)))]
      ring
    · have hij := lt_of_le_of_ne (le_of_not_gt hlt) (Finset.mem_erase.mp hj).1.symm
      rw [if_neg hlt, abs_of_pos (inv_pos.mpr (sub_pos.mpr (hz hij))), one_mul]
  have hs : (∏ j ∈ S, if j < i then (-1 : ℝ) else 1) = (-1 : ℝ) ^ i.val := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    have hset : S.filter (fun j => j < i) = Finset.Iio i := by
      ext j
      simp [S, Finset.mem_Iio]
      omega
    simp [*]
  unfold Lagrange.nodalWeight
  change (∏ j ∈ S, (z i - z j)⁻¹) = _
  rw [← hs, Finset.abs_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl hf

private theorem chebyshev_odd_derivative_abs :
    |(Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).derivative.eval 0| = (2 * m + 1 : ℕ) := by
  rw [Polynomial.Chebyshev.T_derivative_eq_U]
  simp only [eval_mul, eval_intCast, eval_natCast, Int.cast_natCast]
  have he : ((2 * m + 1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) := by omega
  rw [he, Polynomial.Chebyshev.U_eval_two_mul_zero, abs_mul]
  have hs : |((m : ℤ).negOnePow : ℝ)| = 1 := by
    exact_mod_cast Int.abs_negOnePow (m : ℤ)
  grind

/-- Exact total atom variation of the odd Chebyshev derivative rule. -/
theorem lobatto_derivative_rule_variation :
    (∑ i : Fin ((2 * m + 1) + 1), |lobattoDerivativeWeight i|) = (2 * m + 1 : ℕ) := by
  let c := -(Lagrange.nodal Finset.univ (lobattoNode (2 * m + 1))).eval 0
  let r := fun i : Fin ((2 * m + 1) + 1) =>
    |Lagrange.nodalWeight Finset.univ (lobattoNode (2 * m + 1)) i| /
      lobattoNode (2 * m + 1) i ^ 2
  have hr (i : Fin ((2 * m + 1) + 1)) : 0 ≤ r i :=
    div_nonneg (abs_nonneg _) (sq_nonneg _)
  have hw (i : Fin ((2 * m + 1) + 1)) :
      lobattoDerivativeWeight i = c * (-1 : ℝ) ^ i.val * r i :=
    by
      rw [lobattoDerivativeWeight, cardinal_derivative_zero_formula (Finset.mem_univ i) (odd_lobattoNode_ne_zero)
        (odd_lobatto_nodal_derivative_zero)]
      nth_rw 1 [decreasing_nodalWeight_sign
        (lobattoNode_strictAnti (by omega))]
      ring
  have habs (i : Fin ((2 * m + 1) + 1)) :
      |lobattoDerivativeWeight i| = |c| * r i := by
    simp [*]
  have heval (i : Fin ((2 * m + 1) + 1)) :
      lobattoDerivativeWeight i *
        (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval (lobattoNode (2 * m + 1) i) = c * r i := by
    let n' := 2 * m + 1
    have chebyshev_at_lobatto :
        (Polynomial.Chebyshev.T ℝ (n' : ℤ)).eval (lobattoNode n' i) = (-1 : ℝ) ^ i.val := by
      have h := intervalChebyshev_at_node (-1) 1 (by norm_num) (by omega) i
      norm_num [intervalChebyshev, exteriorNode] at h
      exact h
    rw [chebyshev_at_lobatto, hw]
    have hs : ((-1 : ℝ) ^ i.val) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm i.val 2, pow_mul]
      norm_num
    grind
  have hexact :
      (∑ i : Fin ((2 * m + 1) + 1), lobattoDerivativeWeight i * (Polynomial.Chebyshev.T ℝ ((2 * m +
        1 : ℕ) : ℤ)).eval (lobattoNode (2 * m + 1) i)) =
        (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).derivative.eval 0 := by
    apply cardinal_derivative_exact
      (lobattoNode_strictAnti (by omega)).injective.injOn
    simpa using (Polynomial.degree_le_of_natDegree_le (chebyshev_natDegree_le (2 * m + 1))).trans_lt (show
      (2 * m + 1 : WithBot ℕ) < ((2 * m + 1) + 1 : ℕ) by
      exact_mod_cast Nat.lt_succ_self (2 * m + 1))
  simp_rw [heval] at hexact
  rw [← Finset.mul_sum] at hexact
  trans |c| * ∑ i, r i
  · simp_rw [habs]; rw [Finset.mul_sum]
  trans |c * ∑ i, r i|
  · rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg (fun i hi => hr i))]
  rw [hexact, chebyshev_odd_derivative_abs]

/-- Reflection pairs opposite derivative weights; consequently their absolute weights are symmetric. -/
theorem lobattoDerivativeWeight_reflection :
    lobattoDerivativeWeight i.rev = -lobattoDerivativeWeight i := by
  let n := 2 * m + 1
  let z := lobattoNode n
  have hn : 1 ≤ n := by bound
  have hv : Set.InjOn z (Finset.univ : Finset (Fin (n + 1))) :=
    (lobattoNode_strictAnti hn).injective.injOn
  have hpoly : (Lagrange.basis Finset.univ z i.rev).comp (-X) =
      Lagrange.basis Finset.univ z i := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hv
    · have hnat : ((Lagrange.basis Finset.univ z i.rev).comp (-X)).natDegree ≤ n := by
        apply Polynomial.natDegree_comp_le.trans
        simp [Lagrange.natDegree_basis hv (Finset.mem_univ i.rev)]
      apply (Polynomial.degree_le_of_natDegree_le hnat).trans_lt
      simpa using (show (n : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ) by
        exact_mod_cast Nat.lt_succ_self n)
    · rw [Lagrange.degree_basis hv (Finset.mem_univ i)]
      simpa using (show (n : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ) by
        exact_mod_cast Nat.lt_succ_self n)
    · intro j hj
      rw [eval_comp, eval_neg, eval_X, ← lobattoNode_reflection hn]
      by_cases hij : i = j
      · subst j
        rw [Lagrange.eval_basis_self hv (Finset.mem_univ i.rev),
          Lagrange.eval_basis_self hv (Finset.mem_univ i)]
      · change (Lagrange.basis Finset.univ z i.rev).eval (z j.rev) =
          (Lagrange.basis Finset.univ z i).eval (z j)
        simp [*]
  have h := congrArg (fun p : ℝ[X] => p.derivative.eval 0) hpoly
  simp only [derivative_comp, derivative_neg, derivative_X, eval_mul, eval_neg,
    eval_one, eval_comp, eval_X, neg_zero, neg_one_mul] at h
  change -lobattoDerivativeWeight i.rev = lobattoDerivativeWeight i at h
  linarith

/-- Symmetric total variation of the finite derivative rule. -/
theorem lobattoDerivativeWeight_abs_reflection :
    |lobattoDerivativeWeight i.rev| = |lobattoDerivativeWeight i| := by
  rw [lobattoDerivativeWeight_reflection, abs_neg]

/-- Even nodal parity extends derivative exactness by one degree beyond ordinary interpolation. -/
theorem lobatto_derivative_rule_exact_extra (hP : P.degree ≤ (2 * m + 1) + 1) :
    (∑ i : Fin ((2 * m + 1) + 1), lobattoDerivativeWeight i * P.eval (lobattoNode (2 * m + 1) i)) =
      P.derivative.eval 0 := by
  let n := 2 * m + 1
  let z := lobattoNode n
  have hv : Set.InjOn z (Finset.univ : Finset (Fin (n + 1))) :=
    (lobattoNode_strictAnti (by bound)).injective.injOn
  by_cases hp : P.degree < (n + 1 : ℕ)
  · exact cardinal_derivative_exact hv P (by simpa using hp) 0
  have hdeg : P.degree = (n + 1 : ℕ) := le_antisymm hP (le_of_not_gt hp)
  have hp0 : P ≠ 0 := by
    bound
  let W := Lagrange.nodal Finset.univ z
  let Q := P - C P.leadingCoeff * W
  have hCW : (C P.leadingCoeff * W).degree = P.degree := by
    rw [degree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hp0), hdeg]
    simp [W, Lagrange.degree_nodal]
  have hCL : P.leadingCoeff = (C P.leadingCoeff * W).leadingCoeff := by
    simp [leadingCoeff_mul, W, (Lagrange.nodal_monic (s := Finset.univ) (v := z)).leadingCoeff]
  have he (i : Fin (n + 1)) : Q.eval (z i) = P.eval (z i) := by
    simp [Q, W, Lagrange.eval_nodal_at_node (Finset.mem_univ i)]
  have hder : Q.derivative.eval 0 = P.derivative.eval 0 := by
    simp only [Q, derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C]
    change P.derivative.eval 0 - P.leadingCoeff *
      (Lagrange.nodal Finset.univ (lobattoNode (2 * m + 1))).derivative.eval 0 = P.derivative.eval 0
    rw [odd_lobatto_nodal_derivative_zero, mul_zero, sub_zero]
  have hexact := cardinal_derivative_exact hv Q (by
      have h := Polynomial.degree_sub_lt hCW.symm hp0 hCL
      simpa only [Q, hdeg, Finset.card_univ, Fintype.card_fin] using h) 0
  simp_rw [he, hder] at hexact
  exact hexact

/-- The largest odd order at most `D`, used in the paper's derivative rule. -/
def derivativeOrder : ℕ := 2 * ((D - 1) / 2) + 1

include hD

theorem derivativeOrder_bounds :
    derivativeOrder D ≤ D ∧ D ≤ derivativeOrder D + 1 := by
  dsimp [derivativeOrder]
  omega

end

section
/-! Actual finite signed measures representing the paper's finite moment rules. -/

open VectorMeasure Polynomial

section Atomic
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSingletonClass X]

variable (z : ι → X) (w : ι → ℝ)

/-- A finite atomic signed measure, retaining all weights even if atoms coincide. -/
def atomicSignedRule : SignedMeasure X :=
  ∑ i, VectorMeasure.dirac (z i) (w i)

/-- The positive measure of absolute atom weights dominates the total variation. -/
def atomicVariationBound : Measure X :=
  ∑ i, ‖w i‖₊ • Measure.dirac (z i)

/-- Integration against the actual signed measure equals the original finite-sum action. -/
theorem atomicSignedRule_integral (f : X → ℝ) :
    ∫ᵛ x, f x ∂<•(atomicSignedRule z w) = ∑ i, w i * f (z i) := by
  rw [atomicSignedRule, integral_finsetSum_vectorMeasure
    (fun i hi => by
      let x := z i
      let w := w i
      change Integrable f (VectorMeasure.dirac x w).variation
      rw [VectorMeasure.variation_dirac]
      change Integrable f (‖w‖₊ • Measure.dirac x)
      exact (integrable_dirac (enorm_lt_top)).smul_measure_nnreal)]
  simp

theorem atomicSignedRule_variation_le :
    (atomicSignedRule z w).variation ≤ atomicVariationBound z w := by
  apply (VectorMeasure.variation_finsetSum_le Finset.univ _).trans_eq
  simp only [VectorMeasure.variation_dirac]
  rfl

end Atomic
end

section
/-! Total variation and support of the finite signed rules. -/

open VectorMeasure

section Atomic
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSingletonClass X]

variable (z : ι → X) (w : ι → ℝ) (hz : Function.Injective z)

theorem atomicVariationBound_total :
    atomicVariationBound z w Set.univ = ∑ i, ‖w i‖ₑ := by
  simp [atomicVariationBound, Measure.finsetSum_apply, enorm_eq_nnnorm]

theorem atomicSignedRule_totalVariation_le :
    ((atomicSignedRule z w).variation Set.univ).toReal ≤ ∑ i, |w i| := by
  have h := Measure.le_iff.1 (atomicSignedRule_variation_le z w) Set.univ MeasurableSet.univ
  rw [atomicVariationBound_total] at h
  apply (ENNReal.toReal_mono (by simp) h).trans_eq
  rw [ENNReal.toReal_sum (fun i hi => enorm_ne_top)]
  simp

include hz

/-- Distinct atoms give equality of the actual total variation and the atom-weight sum. -/
theorem atomicSignedRule_totalVariation_eq :
    ((atomicSignedRule z w).variation Set.univ).toReal = ∑ i, |w i| := by
  classical
  have hsingleton (i : ι) : (atomicSignedRule z w).variation {z i} = ‖w i‖ₑ := by
    have atomicSignedRule_singleton : atomicSignedRule z w {z i} = w i := by
      classical
      rw [atomicSignedRule, VectorMeasure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        exact VectorMeasure.dirac_apply_of_notMem (by simpa using hz.ne hji)
      · simp
    rw [VectorMeasure.variation_apply_singleton, atomicSignedRule_singleton]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) (fun i => ({z i} : Set X)) := by
    simp [*]
  have hsum := measure_biUnion_finset (μ := (atomicSignedRule z w).variation)
    hdisj (fun i hi => measurableSet_singleton (z i))
  have hupper := Measure.le_iff.1 (atomicSignedRule_variation_le z w) Set.univ MeasurableSet.univ
  rw [atomicVariationBound_total] at hupper
  have he := le_antisymm hupper (by
      simp_rw [hsingleton] at hsum
      rw [← hsum]
      exact measure_mono (Set.subset_univ _))
  rw [he, ENNReal.toReal_sum (fun i hi => enorm_ne_top)]
  simp

end Atomic
end

/-! The fixed shrunk-density-interval estimate in `eq:LB-tauM`. -/

section
variable (a b : ℝ)

def densityIntervalExponent : ℝ :=
  Real.log ((Real.sqrt b + Real.sqrt a) / (Real.sqrt b - Real.sqrt a))

def shrunkDensityExponent (M : ℕ) : ℝ :=
  densityIntervalExponent (a + (M : ℝ)⁻¹) (b - (M : ℝ)⁻¹)

end

variable {a b t : ℝ} (ha : 0 < a) (hab : a < b)
include ha hab

theorem densityIntervalExponent_pos :
    0 < densityIntervalExponent a b := by
  have hsa := Real.sqrt_pos.2 ha
  apply Real.log_pos
  bound

omit hab in
theorem densityIntervalExponent_shrink_mono
    (ht : 0 ≤ t) (hab : a + t < b - t) :
    densityIntervalExponent a b ≤ densityIntervalExponent (a + t) (b - t) := by
  have hab0 : a < b := by linarith
  have hA := Real.sqrt_nonneg a
  have hB := Real.sqrt_nonneg (b - t)
  have hAA : Real.sqrt a ≤ Real.sqrt (a + t) := Real.sqrt_le_sqrt (by linarith)
  have hBB : Real.sqrt (b - t) ≤ Real.sqrt b := Real.sqrt_le_sqrt (by linarith)
  have hden := sub_pos.2 (Real.sqrt_lt_sqrt ha.le hab0)
  unfold densityIntervalExponent
  apply Real.log_le_log (by positivity)
  apply (div_le_div_iff₀ hden (sub_pos.2 (Real.sqrt_lt_sqrt (by linarith : 0 ≤ a + t) hab))).2
  nlinarith

theorem densityIntervalExponent_differentiable_shrink :
    DifferentiableAt ℝ (fun t : ℝ => densityIntervalExponent (a + t) (b - t)) 0 := by
  have hb := ha.trans hab
  have hden :=
    (sub_pos.2 (Real.sqrt_lt_sqrt ha.le hab)).ne'
  have hratio : (Real.sqrt b + Real.sqrt a) / (Real.sqrt b - Real.sqrt a) ≠ 0 := by positivity
  unfold densityIntervalExponent
  apply DifferentiableAt.log
  · apply DifferentiableAt.div
    · apply DifferentiableAt.add
      · exact ((differentiableAt_const b).sub differentiableAt_id).sqrt (by simpa using hb.ne')
      · exact ((differentiableAt_const a).add differentiableAt_id).sqrt (by simpa using ha.ne')
    · apply DifferentiableAt.sub
      · exact ((differentiableAt_const b).sub differentiableAt_id).sqrt (by simpa using hb.ne')
      · exact ((differentiableAt_const a).add differentiableAt_id).sqrt (by simpa using ha.ne')
    · simpa using hden
  · simpa using hratio

end NearlyMinimax
