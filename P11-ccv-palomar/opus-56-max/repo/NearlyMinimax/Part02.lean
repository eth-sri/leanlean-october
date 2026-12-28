module

public import Mathlib
public import NearlyMinimax.PaperGoals

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
open Polynomial Finset
section Cardinal

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

/-- Applying cardinal evaluation weights is evaluation at the chosen point. -/
theorem cardinal_evaluation_exact (s : Finset ι) (v)
    (hv : Set.InjOn v s) (P : F[X]) (hP : P.degree < s.card) (x) :
    ∑ i ∈ s, (Lagrange.basis s v i).eval x * P.eval (v i) = P.eval x := by
  simpa [eval_finset_sum, mul_comm] using (congrArg (fun p => p.eval x) (Lagrange.eq_interpolate hv hP)).symm

/-- Coefficients of cardinal polynomials extract that coefficient exactly. -/
theorem cardinal_coefficient_exact (s : Finset ι) (v)
    (hv : Set.InjOn v s) (P : F[X]) (hP : P.degree < s.card) (a) :
    ∑ i ∈ s, (Lagrange.basis s v i).coeff a * P.eval (v i) = P.coeff a := by
  have h := congrArg (fun p => p.coeff a) (Lagrange.eq_interpolate hv hP)
  simp at h
  grind

/-- Differentiating cardinal interpolation gives the finite derivative rule. -/
theorem cardinal_derivative_exact (s : Finset ι) (v)
    (hv : Set.InjOn v s) (P : F[X]) (hP : P.degree < s.card) (x) :
    ∑ i ∈ s, (Lagrange.basis s v i).derivative.eval x * P.eval (v i) =
      P.derivative.eval x := by
  have h := congrArg (fun p => p.derivative.eval x)
    (Lagrange.eq_interpolate hv hP)
  simp [eval_finset_sum] at h
  grind

/-- The exterior cardinal weight has the product formula in Lemma 3(a). -/
theorem cardinal_weight_at_zero (s) (v : ι → F) (i) :
    (Lagrange.basis s v i).eval 0 = ∏ j ∈ s.erase i, v j / (v j - v i) := by
  simp only [Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul,
    eval_C, eval_sub, eval_X, zero_sub]
  grind

/-- The explicit exterior product rule reproduces every polynomial in its degree range. -/
theorem exterior_product_rule_exact (s : Finset ι) (v)
    (hv : Set.InjOn v s) (P : F[X]) (hP : P.degree < s.card) :
    ∑ i ∈ s, (∏ j ∈ s.erase i, v j / (v j - v i)) * P.eval (v i) = P.eval 0 := by
  grind [cardinal_weight_at_zero, cardinal_evaluation_exact]

/-- The coefficient rule has Kronecker monomial moments. -/
theorem cardinal_coefficient_monomial (s : Finset ι) (v : ι → F)
    (hv : Set.InjOn v s) (a b) (hb : b < s.card) :
    ∑ i ∈ s, (Lagrange.basis s v i).coeff a * v i ^ b =
      if b = a then 1 else 0 := by
  have hd : (X ^ b : F[X]).degree < s.card := by
    simp_all
  simpa [eq_comm] using cardinal_coefficient_exact s v hv _ hd a

end Cardinal

/-- The fixed scalar-response nodes from Lemma 3(c). -/
def responseNode (q) (j : Fin (2 * q + 2)) :=
  (j.val : ℝ) / (2 * q + 1 : ℕ)

theorem responseNode_injective (q) : Function.Injective (responseNode q) := by
  intro i j hij
  have h : (i.val : ℝ) = j.val := by
    grind [responseNode]
  exact Fin.ext (by simp_all)

/-- The scalar-response extraction weights. -/
def responseWeight (q j) :=
  (Lagrange.basis Finset.univ (responseNode q) j).coeff 2

/-- The paper's fixed rule extracts the quadratic coefficient, including zero mass and mean. -/
theorem response_rule_moments (q a) (ha : a ≤ 2 * q + 1) :
    ∑ j : Fin _, responseWeight q j * responseNode q j ^ a =
      if a = 2 then 1 else 0 := cardinal_coefficient_monomial Finset.univ _
    (responseNode_injective q).injOn 2 a (by simpa using by omega)

/-- Exactness of the fixed quadratic-extraction rule on every polynomial of the stated degree. -/
theorem response_rule_exact (q : ℕ) (P : ℝ[X]) (hP : P.degree < 2 * q + 2) :
    ∑ j : Fin _, responseWeight q j * P.eval (responseNode q j) =
      P.coeff 2 := cardinal_coefficient_exact Finset.univ _
    (responseNode_injective q).injOn P (by simp_all) 2

/-- The fixed response rule has zero total mass. -/
theorem response_zero_mass (q) :
    ∑ j : Fin _, responseWeight q j = 0 := by
  simpa using response_rule_moments q 0 (by omega)

/-- A fair sign, represented on the two-point Boolean space. -/
def fairSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem fairSign_abs (b) : |fairSign b| = 1 := by cases b <;> norm_num [fairSign]

private theorem finite_sum_abs_bound [Fintype κ] (g b : κ → ℝ)
    (h : ∀ k, |g k| ≤ b k) : |∑ k, g k| ≤ ∑ k, b k := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (by grind))

section Covariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fixed atoms of the covariance rule. They do not depend on the matrix. -/
def covarianceAtom (C : ℝ) (i j : ι) (s t : Bool) : ι → ℝ :=
  fun k => (fairSign s * (if i = k then 1 else 0) +
    fairSign t * if j = k then 1 else 0) / (2 * C)

/-- The factor `1/4` from fair sign averaging is included in the weight. -/
def covarianceWeight (C) (A : ι → ι → ℝ) (i j s t) :=
  C ^ 2 / 2 * A i j * fairSign s * fairSign t

/-- The finite signed covariance kernel evaluated against a function. -/
def covarianceAction (C A) (f : (ι → ℝ) → ℝ) :=
  ∑ i, ∑ j, ∑ s : Bool, ∑ t : Bool,
    covarianceWeight C A i j s t * f (covarianceAtom C i j s t)

/-- The action is additive in the test function. -/
theorem covarianceAction_add (C A)
    (f g : (ι → ℝ) → ℝ) :
    covarianceAction C A (fun x => f x + g x) =
      covarianceAction C A f + covarianceAction C A g := by
  simp only [covarianceAction, mul_add, Finset.sum_add_distrib]

/-- The action is homogeneous in the test function. -/
theorem covarianceAction_mul (C a A)
    (f : (ι → ℝ) → ℝ) :
    covarianceAction C A (fun x => a * f x) = a * covarianceAction C A f := by
  simp only [covarianceAction, mul_left_comm, Finset.mul_sum]

/-- The action commutes with a finite sum of test functions. -/
theorem covarianceAction_sum (S C A) (f : κ → (ι → ℝ) → ℝ) :
    covarianceAction C A (fun x => ∑ i ∈ S, f i x) =
      ∑ i ∈ S, covarianceAction C A (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [covarianceAction]
  | @insert k S hk ih =>
      simp only [Finset.sum_insert hk]
      rw [covarianceAction_add, ih]

/-- The covariance rule annihilates constants. -/
theorem covariance_zero_mass (C) (A : ι → ι → ℝ) :
    covarianceAction C A (fun _ => 1) = 0 := by
  simp only [covarianceAction, covarianceWeight, mul_one]
  have sign_mass (a) : ∑ s : Bool, ∑ t : Bool, C ^ 2 / 2 * a * fairSign s * fairSign t = 0 := by simp [fairSign]
  simp_rw [sign_mass]
  simp

/-- The covariance rule annihilates each coordinate. -/
theorem covariance_zero_mean (C A) (k : ι) :
    covarianceAction C A (fun x => x k) = 0 := by
  unfold covarianceAction covarianceWeight covarianceAtom
  have sign_mean (a x y) : ∑ s : Bool, ∑ t : Bool,
    C ^ 2 / 2 * a * fairSign s * fairSign t *
      ((fairSign s * x + fairSign t * y) / (2 * C)) = 0 := by
    simp [fairSign]
    ring
  simp_rw [sign_mean]
  simp

/-- For symmetric matrices the covariance rule has precisely the prescribed second moment. -/
theorem covariance_second_moment_symmetric (C A)
    (hC : C ≠ 0) (hA : ∀ i j, A i j = A j i) (k l : ι) :
    covarianceAction C A (fun x => x k * x l) = A k l := by
  rw [(by
    unfold covarianceAction covarianceWeight covarianceAtom
    have sign_second (a x y u v) : ∑ s : Bool, ∑ t : Bool,
      C ^ 2 / 2 * a * fairSign s * fairSign t *
        ((fairSign s * x + fairSign t * y) / (2 * C) *
          ((fairSign s * u + fairSign t * v) / (2 * C))) =
      a / 2 * (x * v + y * u) := by
      simp only [Fintype.sum_bool, fairSign, Bool.false_eq_true, ↓reduceIte]
      grind
    simp_rw [sign_second _ _ _ _ _]
    simp [mul_add, Finset.sum_add_distrib]
    ring : covarianceAction C A (fun x => x k * x l) = (A k l + A l k) / 2), hA l k]
  ring

/-- Each atom lies in the coefficient ball of radius `1/C`. -/
theorem covarianceAtom_mem_ball (C) (hC : 0 < C) (i j : ι) (s t) :
    ∑ k, |covarianceAtom C i j s t k| ≤ C⁻¹ := by
  have hden : 0 < 2 * C := by positivity
  calc
    _ ≤
        ∑ k, (|fairSign s * if i = k then 1 else 0| +
          |fairSign t * if j = k then 1 else 0|) / (2 * C) := by
      gcongr with k hk
      unfold covarianceAtom
      rw [abs_div, abs_of_pos hden]
      exact div_le_div_of_nonneg_right (by grind) (le_of_lt hden)
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp [apply_ite abs]
      ring

/-- The sum of absolute atom weights is the variation bound in the paper. -/
theorem covariance_weight_variation (C) (A : ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ s : Bool, ∑ t : Bool, |covarianceWeight C A i j s t| =
      2 * C ^ 2 * ∑ i, ∑ j, |A i j| := by
  have hw i j s t : |covarianceWeight C A i j s t| = C ^ 2 / 2 * |A i j| := by
    unfold covarianceWeight
    rw [abs_mul, abs_mul, abs_mul, abs_div]
    simp
  simp_rw [hw]
  simp only [Fintype.sum_bool]
  calc
    _ =
      ∑ i, ∑ j, 2 * C ^ 2 * |A i j| := by
        ring
    _ = _ := by simp [Finset.mul_sum]

/-- The signed-rule action is bounded by the atom variation times a uniform bound. -/
theorem covarianceAction_abs_le (C B A)
    (f : (ι → ℝ) → ℝ)
    (hf : ∀ i j s t, |f (covarianceAtom C i j s t)| ≤ B) :
    |covarianceAction C A f| ≤ (2 * C ^ 2 * ∑ i, ∑ j, |A i j|) * B := by
  have ht i j s t :
      |covarianceWeight C A i j s t * f (covarianceAtom C i j s t)| ≤
        |covarianceWeight C A i j s t| * B := by
    simpa using mul_le_mul_of_nonneg_left (hf i j s t) (abs_nonneg _)
  simpa only [covarianceAction, ← Finset.sum_mul, covariance_weight_variation] using finite_sum_abs_bound
    (fun i => ∑ (j : ι), ∑ s : Bool, ∑ t : Bool,
      covarianceWeight C A i j s t * f (covarianceAtom C i j s t))
    (fun i => ∑ (j : ι), ∑ s : Bool, ∑ t : Bool, |covarianceWeight C A i j s t| * B)
    fun i => finite_sum_abs_bound _ _ fun j =>
      finite_sum_abs_bound _ _ (by grind [finite_sum_abs_bound])

end Covariance
end

section
open Polynomial Finset
/-- The nonnegative real inverse hyperbolic cosine on `[1,∞)`. -/
def exteriorTau (x) := Real.log (x + Real.sqrt (x ^ 2 - 1))

theorem cosh_exteriorTau (x) (hx : 1 ≤ x) : Real.cosh (exteriorTau x) = x := by
  have hs : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hinv : (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) := by
    grind
  rw [exteriorTau, Real.cosh_log (by positivity), hinv]
  ring

theorem exteriorTau_nonneg (x) (hx : 1 ≤ x) : 0 ≤ exteriorTau x := by
  apply Real.log_nonneg
  exact hx.trans (by simp)

/-- The two forms of the paper's exterior exponent coincide. -/
theorem exteriorTau_sqrt_ratio (a b) (ha : 0 < a) (hab : a < b) :
    exteriorTau ((a + b) / (b - a)) =
      Real.log ((Real.sqrt b + Real.sqrt a) / (Real.sqrt b - Real.sqrt a)) := by
  have hroot : Real.sqrt (((a + b) / (b - a)) ^ 2 - 1) =
      2 * Real.sqrt a * Real.sqrt b / (b - a) := by
    have hr : 0 ≤ 2 * Real.sqrt a * Real.sqrt b / (b - a) := by positivity
    rw [← Real.sqrt_sq hr]
    grind
  grind [exteriorTau]

/-- A Chebyshev polynomial has degree at most its nonnegative index. -/
theorem chebyshev_natDegree_le (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).natDegree ≤ n := by
  simp

/-- The standard Chebyshev–Lobatto nodes, in decreasing order. -/
def lobattoNode (n) (i : Fin (n + 1)) :=
  Real.cos (i.val * Real.pi / n)

theorem lobattoNode_strictAnti (n) (hn : 1 ≤ n) : StrictAnti (lobattoNode n) := by
  intro i j hij
  have lobatto_angle_mem (i : Fin (n + 1)) : i.val * Real.pi / n ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity)).mpr
      have hi : (i.val : ℝ) ≤ n := by exact_mod_cast by omega
      nlinarith [Real.pi_pos]
  apply Real.strictAntiOn_cos (lobatto_angle_mem i) (lobatto_angle_mem j)
  apply div_lt_div_of_pos_right _ (by positivity)
  apply mul_lt_mul_of_pos_right _ Real.pi_pos
  simp_all

/-- The exterior nodes appearing in the finite moment rule. -/
def exteriorNode (a b n i) :=
  (a + b) / 2 + (b - a) / 2 * lobattoNode n i

theorem exteriorNode_strictAnti (a b) (hab : a < b) (n) (hn : 1 ≤ n) :
    StrictAnti (exteriorNode a b n) := by
  intro i j hij
  unfold exteriorNode
  have h := mul_lt_mul_of_pos_left (lobattoNode_strictAnti n hn hij)
    (by linarith : 0 < (b - a) / 2)
  linarith

theorem exteriorNode_mem (a b) (hab : a ≤ b) (n i) :
    exteriorNode a b n i ∈ Set.Icc a b := by
  unfold exteriorNode lobattoNode
  constructor <;> nlinarith [Real.cos_le_one (i.val * Real.pi / n),
    Real.neg_one_le_cos (i.val * Real.pi / n)]

/-- The explicit cardinal weights from the paper. -/
def exteriorWeight (a b n i) :=
  ∏ j ∈ Finset.univ.erase i,
    exteriorNode a b n j / (exteriorNode a b n j - exteriorNode a b n i)

/-- Chebyshev–Lobatto exterior cardinal weights reproduce evaluation at zero through degree `n`. -/
theorem exterior_rule_exact (a b) (hab : a < b) (n : ℕ) (hn : 1 ≤ n)
    (P : ℝ[X]) (hP : P.degree ≤ n) :
    ∑ i : Fin _, exteriorWeight a b n i * P.eval (exteriorNode a b n i) =
      P.eval 0 := by
  apply exterior_product_rule_exact Finset.univ _
    (exteriorNode_strictAnti a b hab n hn).injective.injOn
  simpa using hP.trans_lt (by exact_mod_cast Nat.lt_succ_self n)

private theorem positive_decreasing_weight_sign (n z)
    (hz : ∀ i, 0 < z i) (hanti : StrictAnti z) (i) :
    ∏ j ∈ Finset.univ.erase i, z j / (z j - z i) =
      (-1 : ℝ) ^ (n - i.val) *
        |∏ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, z j / (z j - z i)| := by
  let S := Finset.univ.erase i
  have hf j (hj : j ∈ S) :
      z j / (z j - z i) = (if i < j then -1 else 1) * |z j / (z j - z i)| := by
    have hji : j ≠ i := by grind
    by_cases hij : i < j
    · rw [if_pos hij, abs_of_neg (div_neg_of_pos_of_neg (hz j)
        (sub_neg.mpr (hanti hij)))]
      ring
    · rw [if_neg hij, abs_of_pos (div_pos (hz j) (sub_pos.mpr (hanti (by omega)))), one_mul]
  have hs : (∏ j ∈ S, if i < j then (-1 : ℝ) else 1) = (-1 : ℝ) ^ (n - i.val) := by
    rw [Finset.prod_ite]
    have hset : S.filter (fun j => i < j) = Finset.Ioi i := by
      grind
    simp_all
  rw [← hs, Finset.abs_prod, ← Finset.prod_mul_distrib]
  grind

/-- The Chebyshev polynomial rescaled to the interval `[a,b]`. -/
def intervalChebyshev (a b : ℝ) (n : ℕ) : ℝ[X] :=
  (Polynomial.Chebyshev.T ℝ n).comp
    ((X - C ((a + b) / 2)) * C ((b - a) / 2)⁻¹)

theorem intervalChebyshev_at_node (a b) (hab : a < b) (n)
    (hn : 1 ≤ n) (i) :
    (intervalChebyshev a b n).eval (exteriorNode a b n i) = (-1) ^ i.val := by
  have hnorm : (exteriorNode a b n i - (a + b) / 2) * ((b - a) / 2)⁻¹ =
      lobattoNode n i := by
    grind [exteriorNode]
  simp only [intervalChebyshev, eval_comp, eval_mul, eval_sub, eval_X, eval_C, hnorm]
  rw [lobattoNode, Polynomial.Chebyshev.T_real_cos]
  simp
  have hang : n * (i.val * Real.pi / n) = i.val * Real.pi := by
    field_simp
  rw [hang]
  simpa using Real.cos_nat_mul_pi_sub 0 i.val

/-- The exact atom variation of the exterior finite rule, expressed through inverse cosh. -/
theorem exterior_rule_variation (a b) (ha : 0 < a) (hab : a < b) (n)
    (hn : 1 ≤ n) :
    ∑ i : Fin _, |exteriorWeight a b n i| =
      Real.cosh (n * exteriorTau ((a + b) / (b - a))) := by
  have hratio : 1 ≤ (a + b) / (b - a) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hnorm : (0 - (a + b) / 2) * ((b - a) / 2)⁻¹ = -((a + b) / (b - a)) := by
    grind
  have heval : (intervalChebyshev a b n).eval 0 =
      (-1) ^ n * Real.cosh (n * exteriorTau ((a + b) / (b - a))) := by
    simp only [intervalChebyshev, eval_comp, eval_mul, eval_sub, eval_X, eval_C, hnorm]
    have chebyshev_eval_neg (x) : (Polynomial.Chebyshev.T ℝ n).eval (-x) =
      (-1) ^ n * (Polynomial.Chebyshev.T ℝ n).eval x := by simp
    rw [chebyshev_eval_neg]
    congr 1
    calc
      _ = (Polynomial.Chebyshev.T ℝ _).eval
        (Real.cosh _) := by
          rw [cosh_exteriorTau _ hratio]
      _ = _ := by
        simp
  have hexact := exterior_rule_exact a b hab n hn _
    ((by
      apply Polynomial.degree_le_of_natDegree_le
      apply Polynomial.natDegree_comp_le.trans
      have hd : ((X - C ((a + b) / 2)) * C ((b - a) / 2)⁻¹).natDegree ≤ 1 := by
        apply Polynomial.natDegree_mul_le.trans
        simp
      exact (Nat.mul_le_mul (chebyshev_natDegree_le n) hd).trans (by simp) : (intervalChebyshev a b n).degree ≤ n))
  have hnode : ∀ i : Fin _, exteriorWeight a b n i *
      (intervalChebyshev a b n).eval (exteriorNode a b n i) =
        (-1) ^ n * |exteriorWeight a b n i| := by
    intro i
    rw [intervalChebyshev_at_node a b hab n hn i]
    nth_rw 1 [(by
      apply positive_decreasing_weight_sign
      · intro j
        exact ha.trans_le (exteriorNode_mem a b (le_of_lt hab) n j).1
      · exact exteriorNode_strictAnti a b hab n hn : exteriorWeight a b n i = (-1) ^ (n - i.val) * |exteriorWeight a b n i|)]
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]
  simp_rw [hnode] at hexact
  rw [← Finset.mul_sum, heval] at hexact
  simp_all

/-- The exterior rule's variation has the exponential bound used in local packet costs. -/
theorem exterior_rule_variation_le_exp (a b) (ha : 0 < a) (hab : a < b)
    (n) (hn : 1 ≤ n) :
    ∑ i : Fin _, |exteriorWeight a b n i| ≤
      Real.exp (n * exteriorTau ((a + b) / (b - a))) := by
  rw [exterior_rule_variation a b ha hab n hn, Real.cosh_eq]
  have hratio : 1 ≤ (a + b) / (b - a) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have ht := mul_nonneg (Nat.cast_nonneg n) (exteriorTau_nonneg _ hratio)
  have he := Real.exp_le_exp.mpr (show
      -(n * exteriorTau _) ≤
      n * exteriorTau _ by linarith)
  linarith
end

section
open Polynomial Finset
/-- The odd-order Chebyshev derivative-rule weights. -/
def lobattoDerivativeWeight (m) (i : Fin (2 * m + 1 + 1)) :=
  (Lagrange.basis Finset.univ (lobattoNode _) i).derivative.eval 0

theorem lobattoNode_reflection (n) (hn : 1 ≤ n) (i) :
    lobattoNode n i.rev = -lobattoNode n i := by
  have hnp : (n : ℝ) ≠ 0 := by positivity
  have hangle : i.rev.val * Real.pi / n =
      Real.pi - i.val * Real.pi / n := by
    simp only [Fin.val_rev]
    rw [show n + 1 - (i.val + 1) = n - i.val by omega, Nat.cast_sub (by omega)]
    grind
  unfold lobattoNode
  simp_all

private theorem odd_lobatto_nodal_derivative_zero (m) :
    (Lagrange.nodal Finset.univ (lobattoNode (2 * m + 1))).derivative.eval 0 = 0 := by
  have h := congrArg (fun p => p.derivative.eval 0) ((by
    rw [Lagrange.nodal, Polynomial.prod_comp]
    simp
    have hf i :
        -X - C (lobattoNode _ i) =
          -1 * (X - C (lobattoNode (2 * m + 1) i.rev)) := by
      grind [lobattoNode_reflection]
    simp_rw [hf]
    rw [Finset.prod_mul_distrib]
    simp
    have heven : (-1 : ℝ[X]) ^ (2 * m + 1 + 1) = 1 := by
      rw [show (2 * m + 1) + 1 = 2 * (m + 1) by omega]
      norm_num
    rw [heven, one_mul]
    exact Fintype.prod_equiv Fin.revPerm _ _ (by simp) : (Lagrange.nodal Finset.univ (lobattoNode (2 * m + 1))).comp (-X) =
    Lagrange.nodal Finset.univ (lobattoNode (2 * m + 1))))
  simp [Polynomial.derivative_comp] at h
  linarith

private theorem chebyshev_at_lobatto (n) (hn : 1 ≤ n) (i : Fin (n + 1)) :
    (Polynomial.Chebyshev.T ℝ n).eval (lobattoNode n i) = (-1) ^ i.val := by
  have h := intervalChebyshev_at_node (-1) 1 (by norm_num) n hn i
  simpa [intervalChebyshev, exteriorNode] using h

/-- Exact total atom variation of the odd Chebyshev derivative rule. -/
theorem lobatto_derivative_rule_variation (m) :
    ∑ i : Fin _, |lobattoDerivativeWeight m i| = (2 * m + 1 : ℕ) := by
  let c := -(Lagrange.nodal Finset.univ (lobattoNode (2 * m + 1))).eval 0
  let r := fun i =>
    |Lagrange.nodalWeight Finset.univ (lobattoNode _) i| /
      lobattoNode (2 * m + 1) i ^ 2
  have hr i : 0 ≤ r i :=
    by positivity
  have hw i :
      lobattoDerivativeWeight m i = c * (-1) ^ i.val * r i :=
    by
      have cardinal_derivative_zero_formula (z : (Fin (2 * m + 1 + 1)) → ℝ) (hzi : z i ≠ 0) (hW : (Lagrange.nodal Finset.univ z).derivative.eval 0 = 0) : (Lagrange.basis Finset.univ z i).derivative.eval 0 =
        -(Lagrange.nodal Finset.univ z).eval 0 * Lagrange.nodalWeight Finset.univ z i / z i ^ 2 := by
        have hi := (Finset.mem_univ i)
        have h := congrArg (fun p => p.derivative.eval 0)
          ((by
            have hb : Lagrange.basis Finset.univ z i = C (Lagrange.nodalWeight Finset.univ z i) *
                Lagrange.nodal (Finset.univ.erase i) z := by
              rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
                ← Lagrange.nodal_erase_eq_nodal_div hi]
            rw [hb, Lagrange.nodal_eq_mul_nodal_erase hi]
            ring : Lagrange.basis Finset.univ z i * (X - C (z i)) =
            C (Lagrange.nodalWeight Finset.univ z i) * Lagrange.nodal Finset.univ z))
        simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul, eval_sub, eval_X, eval_C, zero_sub, sub_zero, mul_one, zero_mul, zero_add, hW, mul_zero] at h
        have he := Lagrange.eval_basis_not_at_node hi (Ne.symm hzi)
        grind
      rw [lobattoDerivativeWeight, cardinal_derivative_zero_formula
        _ ((by
          intro hz
          have hrev := lobattoNode_reflection _ (by omega) i
          have hi : i.rev = i := (lobattoNode_strictAnti _ (by omega)).injective (by linarith)
          grind))
        (odd_lobatto_nodal_derivative_zero m)]
      have decreasing_nodalWeight_sign (z) (hz : StrictAnti z) : Lagrange.nodalWeight Finset.univ z i =
        (-1 : ℝ) ^ i.val * |Lagrange.nodalWeight Finset.univ z i| := by
        let S := Finset.univ.erase i
        have hf j (hj : j ∈ S) :
            (z i - z j)⁻¹ = (if j < i then -1 else 1) * |(z i - z j)⁻¹| := by
          have hji : j ≠ i := by grind
          by_cases hlt : j < i
          · rw [if_pos hlt, abs_of_neg (inv_lt_zero.mpr (sub_neg.mpr (hz hlt)))]
            ring
          · have hij : i < j := by omega
            rw [if_neg hlt, abs_of_pos (inv_pos.mpr (sub_pos.mpr (hz hij))), one_mul]
        have hs : (∏ j ∈ S, if j < i then (-1 : ℝ) else 1) = (-1 : ℝ) ^ i.val := by
          rw [Finset.prod_ite]
          have hset : S.filter fun j => j < i = Finset.Iio i := by
            grind
          simp_all
        unfold Lagrange.nodalWeight
        rw [← hs, Finset.abs_prod, ← Finset.prod_mul_distrib]
        grind
      nth_rw 1 [decreasing_nodalWeight_sign _
        (lobattoNode_strictAnti _ (by omega))]
      ring
  have habs i :
      |lobattoDerivativeWeight m i| = |c| * r i := by
    simp_all
  have heval i :
      lobattoDerivativeWeight m i *
        (Polynomial.Chebyshev.T ℝ (2 * m + 1 : ℕ)).eval (lobattoNode _ i) = c * r i := by
    rw [chebyshev_at_lobatto _ (by omega) i, hw]
    have hs : ((-1 : ℝ) ^ i.val) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm i.val 2]
      norm_num
    grind
  have hexact : ∑ i : Fin _, lobattoDerivativeWeight m i * (Chebyshev.T ℝ ↑(2 * m + 1)).eval (lobattoNode _ i) =
    (Chebyshev.T ℝ ↑(2 * m + 1)).derivative.eval 0 := by
    apply cardinal_derivative_exact Finset.univ _
      (lobattoNode_strictAnti _ (by omega)).injective.injOn
    simpa using ((Polynomial.degree_le_of_natDegree_le (chebyshev_natDegree_le (2 * m + 1)))).trans_lt (by
      exact_mod_cast by simp)
  simp_rw [heval] at hexact
  rw [← Finset.mul_sum] at hexact
  calc
    _ =
        |c| * ∑ i, r i := by simp_rw [habs]; rw [Finset.mul_sum]
    _ = |c * ∑ i, r i| := by
      rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun i hi => hr i)]
    _ = _ := by rw [hexact, (by
      rw [Polynomial.Chebyshev.T_derivative_eq_U]
      simp only [eval_mul, eval_natCast, Int.cast_natCast]
      have he : (2 * m + 1 : ℕ) - 1 = 2 * (m : ℤ) := by omega
      rw [he, Polynomial.Chebyshev.U_eval_two_mul_zero, abs_mul]
      have hs : |((m : ℤ).negOnePow : ℝ)| = 1 := by
        simp
      grind : |(Polynomial.Chebyshev.T ℝ (2 * m + 1 : ℕ)).derivative.eval 0| = (2 * m + 1 : ℕ))]

/-- Symmetric total variation of the finite derivative rule. -/
theorem lobattoDerivativeWeight_abs_reflection (m i) :
    |lobattoDerivativeWeight m i.rev| = |lobattoDerivativeWeight m i| := by
  rw [(by
    let n := 2 * m + 1
    let z := lobattoNode n
    have hn : 1 ≤ n := by omega
    have hv : Set.InjOn z (Finset.univ : Finset (Fin (n + 1))) :=
      (lobattoNode_strictAnti n hn).injective.injOn
    have hpoly := by
      apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hv
      · have hnat : ((Lagrange.basis Finset.univ z i.rev).comp (-X)).natDegree ≤ n := by
          apply Polynomial.natDegree_comp_le.trans
          simp_all
        apply (Polynomial.degree_le_of_natDegree_le hnat).trans_lt
        simpa using by
          exact_mod_cast Nat.lt_succ_self n
      · rw [Lagrange.degree_basis hv (Finset.mem_univ i)]
        simpa using by
          exact_mod_cast Nat.lt_succ_self n
      · intro j hj
        rw [eval_comp, eval_neg, eval_X, ← lobattoNode_reflection n hn j]
        by_cases hij : i = j
        · subst j
          rw [Lagrange.eval_basis_self hv (Finset.mem_univ i.rev),
            Lagrange.eval_basis_self hv (Finset.mem_univ i)]
        · change (Lagrange.basis Finset.univ z i.rev).eval (z j.rev) =
            (Lagrange.basis Finset.univ z i).eval _
          simp_all
    have h := congrArg (fun p => p.derivative.eval 0) hpoly
    simp [derivative_comp] at h
    change -lobattoDerivativeWeight m i.rev = lobattoDerivativeWeight m i at h
    linarith : lobattoDerivativeWeight m i.rev = -lobattoDerivativeWeight m i), abs_neg]

/-- Even nodal parity extends derivative exactness by one degree beyond ordinary interpolation. -/
theorem lobatto_derivative_rule_exact_extra (m : ℕ) (P : ℝ[X])
    (hP : P.degree ≤ 2 * m + 1 + 1) :
    ∑ i : Fin _, lobattoDerivativeWeight m i * P.eval (lobattoNode _ i) =
      P.derivative.eval 0 := by
  let n := 2 * m + 1
  let z := lobattoNode n
  have hv : Set.InjOn z (Finset.univ : Finset (Fin (n + 1))) :=
    (lobattoNode_strictAnti n (by omega)).injective.injOn
  by_cases hp : P.degree < n + 1
  · exact cardinal_derivative_exact Finset.univ z hv P (by simp_all) 0
  have hdeg : P.degree = (n + 1 : ℕ) := le_antisymm hP (le_of_not_gt hp)
  have hp0 : P ≠ 0 := by
    intro hzero
    simp_all
  let W := Lagrange.nodal Finset.univ z
  let Q := P - C P.leadingCoeff * W
  have hCW : (C P.leadingCoeff * W).degree = P.degree := by
    rw [degree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hp0), hdeg]
    simp [W]
  have hCL : P.leadingCoeff = (C P.leadingCoeff * W).leadingCoeff := by
    simp [W, (Lagrange.nodal_monic (s := Finset.univ) (v := z)).leadingCoeff]
  have he i : Q.eval (z i) = P.eval (z i) := by
    simp [Q, W, Lagrange.eval_nodal_at_node _]
  have hder : Q.derivative.eval 0 = P.derivative.eval 0 := by
    simp only [Q, derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C]
    rw [odd_lobatto_nodal_derivative_zero, mul_zero, sub_zero]
  have hexact := cardinal_derivative_exact Finset.univ z hv Q (by
    simpa [hdeg] using Polynomial.degree_sub_lt hCW.symm hp0 hCL) 0
  simp_rw [he, hder] at hexact
  exact hexact

/-- The largest odd order at most `D`, used in the paper's derivative rule. -/
def derivativeOrder (D) := 2 * ((D - 1) / 2) + 1

theorem derivativeOrder_bounds (D) (hD : 1 ≤ D) :
    derivativeOrder D ≤ D ∧ D ≤ derivativeOrder D + 1 := by
  grind [derivativeOrder]

end

section
open VectorMeasure Polynomial
section Atomic
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- A finite atomic signed measure, retaining all weights even if atoms coincide. -/
def atomicSignedRule (z : ι → X) (w : ι → ℝ) : SignedMeasure X :=
  ∑ i, VectorMeasure.dirac (z i) (w i)

/-- The positive measure of absolute atom weights dominates the total variation. -/
def atomicVariationBound (z : ι → X) (w : ι → ℝ) :=
  ∑ i, ‖w i‖₊ • Measure.dirac (z i)

private theorem atomic_dirac_integrable (x) (w : ℝ) (f : X → ℝ) :
    (VectorMeasure.dirac x w).Integrable f := by
  change Integrable f _
  rw [VectorMeasure.variation_dirac]
  exact (integrable_dirac (by simp)).smul_measure_nnreal

/-- Integration against the actual signed measure equals the original finite-sum action. -/
theorem atomicSignedRule_integral (z) (w : ι → ℝ) (f : X → ℝ) :
    ∫ᵛ x, f x ∂<•atomicSignedRule z w = ∑ i, w i * f (z i) := by
  rw [atomicSignedRule, integral_finsetSum_vectorMeasure
    (by simp [atomic_dirac_integrable])]
  simp

theorem atomicSignedRule_variation_le (z : ι → X) (w) :
    (atomicSignedRule z w).variation ≤ atomicVariationBound z w := by
  apply (VectorMeasure.variation_finsetSum_le Finset.univ _).trans_eq
  simp
  rfl

end Atomic
end

section
open VectorMeasure
section Atomic
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSingletonClass X]

theorem atomicVariationBound_total (z : ι → X) (w) :
    atomicVariationBound z w Set.univ = ∑ i, ‖w i‖ₑ := by
  simp [atomicVariationBound, enorm_eq_nnnorm]

theorem atomicSignedRule_totalVariation_le (z : ι → X) (w) :
    ((atomicSignedRule z w).variation Set.univ).toReal ≤ ∑ i, |w i| := by
  have h := Measure.le_iff.1 (atomicSignedRule_variation_le z w) Set.univ MeasurableSet.univ
  rw [atomicVariationBound_total] at h
  apply (ENNReal.toReal_mono (by simp) h).trans_eq
  rw [ENNReal.toReal_sum (by simp)]
  simp

/-- Distinct atoms give equality of the actual total variation and the atom-weight sum. -/
theorem atomicSignedRule_totalVariation_eq (z : ι → X) (w)
    (hz : Function.Injective z) :
    ((atomicSignedRule z w).variation Set.univ).toReal = ∑ i, |w i| := by
  classical
  have hsingleton i : (atomicSignedRule z w).variation {z i} = ‖w i‖ₑ := by
    rw [VectorMeasure.variation_apply_singleton, (by
      classical
      rw [atomicSignedRule, VectorMeasure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        exact VectorMeasure.dirac_apply_of_notMem (by tauto)
      simp : atomicSignedRule z w {z i} = w i)]
  have hdisj : Set.PairwiseDisjoint ↑(Finset.univ : Finset ι) fun i => ({z i} : Set X) := by
    simp_all
  have hsum := measure_biUnion_finset (μ := (atomicSignedRule z w).variation)
    hdisj (by simp)
  have hlower : ∑ i, ‖w i‖ₑ ≤ (atomicSignedRule z w).variation Set.univ := by
    simp_rw [hsingleton] at hsum
    rw [← hsum]
    exact measure_mono (Set.subset_univ _)
  have hupper := Measure.le_iff.1 (atomicSignedRule_variation_le z w) Set.univ MeasurableSet.univ
  rw [atomicVariationBound_total] at hupper
  rw [le_antisymm hupper hlower, ENNReal.toReal_sum (by simp)]
  simp

end Atomic

section Covariance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Covariance
end

section
open Polynomial
def densityDerivativeWeight (D) (j : Fin (derivativeOrder D + 1)) :=
  lobattoDerivativeWeight _ j

/-- The exponent selected by one first-derivative mark in every coordinate. -/
def densityUnitExponent (r) : Fin r →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun _ => 1) (by simp)

@[simp] theorem densityUnitExponent_apply (r i) :
    densityUnitExponent r i = 1 := by rfl

@[simp] theorem densityUnitExponent_degree (r) :
    (densityUnitExponent r).degree = r := by
  simp [Finsupp.degree_eq_sum]

/-- Actual product of the finite Chebyshev derivative marks. -/
def densityDerivativeAction (r D) (f : (Fin r → ℝ) → ℝ) :=
  ∑ h : Fin r → Fin _,
    (∏ l, densityDerivativeWeight D (h l)) *
      f fun l => lobattoNode _ (h l)

/-- Each mark acts on one affine density factor. -/
def densityModulationPolynomial {ι : Type*} (r) (B : ι → Fin r → ℝ)
    (i) :=
  ∑ l, MvPolynomial.C (B i l) * MvPolynomial.X l

/-- The product of the incoming densities after their affine mark reset. -/
def densityResetPolynomial [DecidableEq ι] (S r z t) (p : ι → ℝ) (B) :=
  ∏ i ∈ S, (MvPolynomial.C z + MvPolynomial.C (t * p i) *
    densityModulationPolynomial r B i)

theorem densityResetPolynomial_totalDegree [DecidableEq ι] (S r z t p) (B : ι → Fin r → ℝ) :
    (densityResetPolynomial S r z t p B).totalDegree ≤ S.card := by
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · simp
      · exact (((by
        apply MvPolynomial.IsHomogeneous.sum
        intro l _
        exact MvPolynomial.isHomogeneous_C_mul_X _ _ : (densityModulationPolynomial r B i).IsHomogeneous 1)).C_mul (t * p i)).totalDegree_le
    _ = _ := by simp

/-- The quadratic density-interval margin in the manuscript. -/
def densityMargin (a b z : ℝ) := (z - a) * (b - z) / (b - a)

theorem densityMargin_bounds (a b) (hab : a < b) (z) (hz : z ∈ Icc a b) :
    0 ≤ densityMargin a b z ∧ densityMargin a b z ≤ z - a ∧
      densityMargin a b z ≤ b - z ∧ densityMargin a b z ≤ (b - a) / 4 := by
  have hba := sub_pos.mpr hab
  have hn := sub_nonneg.mpr hz.1
  have hm := sub_nonneg.mpr hz.2
  dsimp [densityMargin]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hba).mpr
    nlinarith
  · apply (div_le_iff₀ hba).mpr
    nlinarith
  · apply (div_le_iff₀ hba).mpr
    nlinarith [sq_nonneg (z - (a + b) / 2)]

theorem densityMargin_zero_ne (a b) (ha : 0 < a) (hab : a < b) :
    densityMargin a b 0 ≠ 0 := div_ne_zero (by nlinarith)
    (by positivity)

def densityMarginPolynomial (a b : ℝ) :=
  (X - C a) * (C b - X) * C (b - a)⁻¹

@[simp] theorem densityMarginPolynomial_eval (a b z) :
    (densityMarginPolynomial a b).eval z = densityMargin a b z := by
  simp [densityMarginPolynomial, densityMargin, div_eq_mul_inv]

def densityCountPolynomial (a b k r) :=
  X ^ (k - r) * densityMarginPolynomial a b ^ r

@[simp] theorem densityCountPolynomial_eval (a b z k r) :
    (densityCountPolynomial a b k r).eval z = z ^ (k - r) * densityMargin a b z ^ r := by
  simp [densityCountPolynomial]

theorem densityCountPolynomial_natDegree (a b k r) (hrk : r ≤ k) :
    (densityCountPolynomial a b k r).natDegree ≤ k + r := by
  apply natDegree_mul_le.trans
  have hp := natDegree_pow_le (n := r).trans
    (Nat.mul_le_mul_left r ((by
      apply natDegree_mul_le.trans
      have h₁ : (X - C a).natDegree ≤ 1 :=
        by simp
      have h₂ : (C b - X).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (by simp)
      have hm := natDegree_mul_le (q := C b - X).trans (add_le_add h₁ h₂)
      grind : (densityMarginPolynomial a b).natDegree ≤ 2)))
  simp only [natDegree_X_pow]
  omega

/-- The actual exterior count factor, including counts above the cutoff. -/
def densityCountCoefficient (a b m r k) :=
  (∑ j : Fin _, exteriorWeight a b _ j *
    (exteriorNode a b _ j ^ (k - r) *
      densityMargin a b (exteriorNode a b (m + r) j) ^ r)) / densityMargin a b 0 ^ r

/-- Exact target-count selection is derived from the concrete exterior
rule: every other count through m is annihilated. -/
theorem densityCountCoefficient_exact (a b) (ha : 0 < a) (hab : a < b)
    (m r k) (hr : 1 ≤ r) (hrk : r ≤ k) (hkm : k ≤ m) :
    densityCountCoefficient a b m r k = if k = r then 1 else 0 := by
  have hdeg : (densityCountPolynomial a b k r).degree ≤ m + r :=
    degree_le_natDegree.trans (by
      exact_mod_cast by grind [densityCountPolynomial_natDegree])
  have he := exterior_rule_exact a b hab (m + r) (by omega)
    _ hdeg
  simp at he
  unfold densityCountCoefficient
  rw [he]
  by_cases hkr : k = r
  · subst k
    simp [pow_ne_zero r (densityMargin_zero_ne a b ha hab)]
  · have hpos : k - r ≠ 0 := by omega
    simp_all

/-- The incoming density is reset exactly as in (LB-loc-update). -/
def localDensityReset {ι : Type*} (a b r z)
    (ε : Fin r → ℝ) (p : ι → ℝ) (B : ι → Fin r → ℝ) (i) :=
  z + densityMargin a b z / (r * b) * p i * ∑ l, ε l * B i l

theorem localDensityReset_slope_bound {ι : Type*} (a b) (ha : 0 < a) (hab : a < b)
    (r) (hr : 1 ≤ r) (z) (hz : z ∈ Icc a b)
    (ε : Fin r → ℝ) (hε : ∀ l, |ε l| ≤ 1) (B : ι → Fin r → ℝ) (i)
    (hB : ∀ l, |B i l| ≤ 1) :
    |densityMargin a b z / (r * b) * ∑ l, ε l * B i l| ≤
      (b - a) / (4 * b) := by
  have hb := ha.trans hab
  have hθ := densityMargin_bounds a b hab z hz
  have hsum : |∑ l, ε l * B i l| ≤ r := by
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin r, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro l _
        simpa using (mul_le_mul (hε l) (hB l) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      _ = _ := by simp
  have hcoef : 0 ≤ densityMargin a b z / (r * b) :=
    div_nonneg hθ.1 (by positivity)
  rw [abs_mul, abs_of_nonneg hcoef]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left hsum hcoef
    _ = _ := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hθ.2.2.2 hb.le
    _ = _ := by ring

theorem localDensityReset_mem_interval (a b) (ha : 0 < a) (hab : a < b)
    (r) (hr : 1 ≤ r) (z) (hz : z ∈ Icc a b)
    (ε) (hε : ∀ l, |ε l| ≤ 1) (p B) (i : ι) (hp : p i ∈ Icc a b) (hB : ∀ l, |B i l| ≤ 1) :
    localDensityReset a b r z ε p B i ∈ Icc a b := by
  have hb : 0 < b := ha.trans hab
  have hθ := densityMargin_bounds a b hab z hz
  have hp0 : 0 ≤ p i := ha.le.trans hp.1
  have hsum : |∑ l, ε l * B i l| ≤ r := by
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin r, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro l _
        simpa using (mul_le_mul (hε l) (hB l) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      _ = _ := by simp
  have hcoef : 0 ≤ densityMargin a b z / (r * b) :=
    div_nonneg hθ.1 (by positivity)
  have hshift : |densityMargin a b z / (r * b) * p i * ∑ l, ε l * B i l| ≤
      densityMargin a b z := by
    rw [abs_mul, abs_mul, abs_of_nonneg hcoef, abs_of_nonneg hp0]
    calc
      _ ≤ densityMargin a b z / (r * b) * p i * r :=
        by gcongr
      _ = _ := by field_simp
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hp.2 (div_nonneg hθ.1 hb.le)
      _ = _ := div_mul_cancel₀ _ hb.ne'
  grind [localDensityReset]

/-- Symmetrization is the square-free coefficient divided by r!: it is
independent of any ordering chosen for the observation subset. -/
def densitySeparatedSym [DecidableEq ι] (r B) (S : Finset ι) :=
  (∏ i ∈ S, densityModulationPolynomial r B i).coeff (densityUnitExponent r) /
    r.factorial

def densityPacketPrefactor (a b) (r : ℕ) :=
  r ^ r / r.factorial * (b / densityMargin a b 0) ^ r

/-- The exact finite action of Gamma_{r,m}. -/
def densityPacketAction (a b m r D) (f : ℝ → (Fin r → ℝ) → ℝ) :=
  densityPacketPrefactor a b r * ∑ j : Fin _,
    exteriorWeight a b _ j *
      densityDerivativeAction r D (f (exteriorNode a b (m + r) j))

theorem densityModulationPolynomial_homogeneous (r B) (i : ι) :
    (densityModulationPolynomial r B i).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro l _
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

theorem density_packet_product_exact [DecidableEq ι]
    (S a b) (ha : 0 < a) (hab : a < b)
    (m r D) (hr : 1 ≤ r) (hD : 1 ≤ D) (hSD : S.card ≤ D)
    (p) (B : ι → Fin r → ℝ) :
    densityPacketAction a b m r D (fun z ε => ∏ i ∈ S, localDensityReset a b r z ε p B i) =
      densityCountCoefficient a b m r S.card *
        ∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) * densitySeparatedSym r B U := by
  have hb : b ≠ 0 := by linarith
  unfold densityPacketAction localDensityReset
  have density_derivative_product_exact (z t) (p : ι → ℝ) (B) : densityDerivativeAction r D (fun ε => ∏ i ∈ S, (z + t * p i * ∑ l, ε l * B i l)) =
    z ^ (S.card - r) * t ^ r *
      ∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
        (∏ i ∈ U, densityModulationPolynomial r B i).coeff (densityUnitExponent r) := by
    have hf : (fun ε => ∏ i ∈ S, (z + t * p i * ∑ l, ε l * B i l)) =
        fun ε => MvPolynomial.eval ε (densityResetPolynomial S r z t p B) := by
      have densityResetPolynomial_eval (ε) : MvPolynomial.eval ε (densityResetPolynomial S r z t p B) =
        ∏ i ∈ S, (z + t * p i * ∑ l, ε l * B i l) := by
        simp [densityResetPolynomial, densityModulationPolynomial]
        grind
      simp [densityResetPolynomial_eval]
    have densityDerivativeAction_polynomial (P) (hP : ∀ d ∈ P.support, ∀ l, d l ≤ D) : densityDerivativeAction r D (fun ε => MvPolynomial.eval ε P) =
      P.coeff (densityUnitExponent r) := by
      unfold densityDerivativeAction
      simp [MvPolynomial.eval_eq', Finset.mul_sum]
      rw [Finset.sum_comm]
      have hm d :
          ∑ h : Fin r → Fin _,
            (∏ l, densityDerivativeWeight D (h l)) *
              (P.coeff d * ∏ l, lobattoNode _ (h l) ^ d l) =
            P.coeff d *
              ∑ h : Fin r → Fin _,
                (∏ l, densityDerivativeWeight D (h l)) *
                  ∏ l, lobattoNode _ (h l) ^ d l := by
        rw [Finset.mul_sum]
        grind
      have densityDerivativeAction_monomial (d) (hd : ∀ l, d l ≤ D) : densityDerivativeAction r D (fun ε => ∏ l, ε l ^ d l) =
        if d = densityUnitExponent r then 1 else 0 := by
        unfold densityDerivativeAction
        simp_rw [← Finset.prod_mul_distrib]
        rw [← Fintype.prod_sum fun l j =>
          densityDerivativeWeight D j * lobattoNode _ j ^ d l]
        have derivative_rule_monomial (k) (hk : k ≤ D) : ∑ j : Fin _,
          densityDerivativeWeight D j *
            lobattoNode _ j ^ k = if k = 1 then 1 else 0 := by
          have hp : (X ^ k : ℝ[X]).degree ≤ D := by
            simp_all
          simpa [densityDerivativeWeight, ← coeff_zero_eq_eval_zero, coeff_derivative, eq_comm] using (by
            apply lobatto_derivative_rule_exact_extra
            exact hp.trans (by exact_mod_cast (derivativeOrder_bounds D hD).2) : ∑ i : Fin (derivativeOrder D + 1),
            lobattoDerivativeWeight _ i * (X ^ k).eval (lobattoNode _ i) =
            (X ^ k).derivative.eval 0)
        simp_rw [derivative_rule_monomial _ (hd _)]
        by_cases he : d = densityUnitExponent r
        · simp_all
        · rw [if_neg he]
          obtain ⟨l, hl⟩ : ∃ l, d l ≠ 1 := by
            by_contra hn
            apply he
            ext l
            simp_all
          apply Finset.prod_eq_zero (Finset.mem_univ l)
          grind
      have he d (hd : d ∈ P.support) :
          ∑ h : Fin r → Fin _,
            (∏ l, densityDerivativeWeight D _) *
              ∏ l, lobattoNode _ _ ^ d l =
            if d = densityUnitExponent r then 1 else 0 :=
        densityDerivativeAction_monomial d (by grind)
      calc
        _ = ∑ d ∈ P.support, P.coeff d * (if d = densityUnitExponent r then 1 else 0) := by
          apply Finset.sum_congr rfl
          grind
        _ = _ := by
          simp_all
    rw [hf, densityDerivativeAction_polynomial]
    · classical
      unfold densityResetPolynomial
      simp_rw [add_comm (MvPolynomial.C z)]
      rw [Finset.prod_add]
      simp only [MvPolynomial.coeff_sum]
      have he U (hU : U ∈ S.powerset) :
          ((∏ i ∈ U, MvPolynomial.C (t * p i) * densityModulationPolynomial r B i) *
            ∏ i ∈ S \ U, MvPolynomial.C z).coeff (densityUnitExponent r) =
          z ^ (S \ U).card * t ^ U.card * (∏ i ∈ U, p i) *
            (∏ i ∈ U, densityModulationPolynomial r B i).coeff (densityUnitExponent r) := by
        rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
        simp [Finset.prod_mul_distrib]
        ring
      rw [Finset.sum_congr rfl he]
      have hz (U : Finset ι) (hU : U ∈ S.powerset) :
          z ^ (S \ U).card * t ^ U.card * (∏ i ∈ U, p i) *
            (∏ i ∈ U, densityModulationPolynomial r B i).coeff (densityUnitExponent r) =
          if U.card = r then
            z ^ (S.card - r) * t ^ r * ((∏ i ∈ U, p i) *
              (∏ i ∈ U, densityModulationPolynomial r B i).coeff (densityUnitExponent r))
          else 0 := by
        by_cases hc : U.card = r
        · grind
        · have hzero := (MvPolynomial.IsHomogeneous.prod U
            (densityModulationPolynomial r B) (fun _ => 1)
            (by simp [densityModulationPolynomial_homogeneous])).coeff_eq_zero (d := densityUnitExponent r) (by simpa using Ne.symm hc)
          grind
      rw [Finset.sum_congr rfl hz, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter, ← Finset.mul_sum]
    · intro d hd l
      exact (MvPolynomial.le_degreeOf_of_mem_support l hd).trans
        ((MvPolynomial.degreeOf_le_totalDegree _ _).trans
          (by grind [densityResetPolynomial_totalDegree]))
  simp_rw [density_derivative_product_exact]
  unfold densityCountCoefficient densitySeparatedSym
  have hsum : ∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
      ((∏ i ∈ U, densityModulationPolynomial r B i).coeff (densityUnitExponent r) /
        r.factorial) =
      (∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
        (∏ i ∈ U, densityModulationPolynomial r B i).coeff (densityUnitExponent r)) /
        r.factorial := by simp_rw [← mul_div_assoc]; rw [Finset.sum_div]
  rw [hsum]
  unfold densityPacketPrefactor
  simp [div_pow, mul_pow]
  rw [Finset.mul_sum]
  calc
    _ = ∑ j : Fin _,
      exteriorWeight a b _ j *
        (exteriorNode a b _ j ^ (S.card - r) *
          densityMargin a b (exteriorNode a b _ j) ^ r) / densityMargin a b 0 ^ r *
        ((∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) *
          (∏ i ∈ U, densityModulationPolynomial r B i).coeff _) /
          r.factorial) := by
      apply Finset.sum_congr rfl
      intro j _
      field_simp
    _ = _ := by simp [← Finset.sum_mul, Finset.sum_div]

private def densityAssignmentExponent (r) (f : Fin r → Fin r) :=
  ∑ i, Finsupp.single (f i) 1

private theorem densityAssignmentExponent_eq_unit_iff (r f) :
    densityAssignmentExponent r f = densityUnitExponent r ↔ Function.Bijective f := by
  classical
  constructor
  · intro he
    have hs : Function.Surjective f := by
      intro l
      by_contra hn
      have hne i : f i ≠ l := by tauto
      have hv := congrArg (fun d => d l) he
      simp [densityAssignmentExponent, hne] at hv
    exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  · intro hf
    let e := Equiv.ofBijective f hf
    change ∑ i, Finsupp.single (e i) 1 = densityUnitExponent r
    rw [e.sum_comp fun l => Finsupp.single l 1]
    ext l
    simp

/-- Coefficient-based symmetrization agrees with the paper's average over
permutations, for every enumeration of a cardinality-r subset. -/
theorem densitySeparatedSym_eq_permutation_average [DecidableEq ι]
    (r B) (S : Finset ι) (e : Fin r ≃ S) :
    densitySeparatedSym r B S =
      (∑ σ : Equiv.Perm _, ∏ i, B (e i) (σ i)) / r.factorial := by
  unfold densitySeparatedSym
  have he : ∏ i ∈ S, densityModulationPolynomial r B i =
      ∏ i : Fin r, densityModulationPolynomial r (fun i l => B (e i) l) i := by
    rw [← Finset.prod_coe_sort]
    exact (e.prod_comp _).symm
  have density_linear_product_permanent (B) : (∏ i, densityModulationPolynomial r B i).coeff (densityUnitExponent r) =
    ∑ σ : Equiv.Perm _, ∏ i, B i (σ i) := by
    classical
    unfold densityModulationPolynomial
    rw [Fintype.prod_sum]
    simp_rw [MvPolynomial.C_mul_X_eq_monomial]
    have hm f :
        ∏ i, MvPolynomial.monomial _ _ =
        MvPolynomial.monomial (densityAssignmentExponent r f) (∏ i, B i (f i)) :=
      (MvPolynomial.monomial_sum_prod Finset.univ _ _).symm
    simp_rw [hm]
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    simp only [densityAssignmentExponent_eq_unit_iff]
    have hs : (∑ f : Fin r → Fin r, if Function.Bijective f then ∏ i, B i (f i) else 0) =
        ∑ f : {f : Fin r → Fin r // Function.Bijective f}, ∏ i, B i (f.1 i) := by
      apply Finset.sum_congr_set {f : Fin r → Fin r | Function.Bijective f}
      all_goals grind
    rw [hs]
    apply Fintype.sum_equiv Equiv.bijectiveEquiv
    simp
  rw [he, density_linear_product_permanent]

theorem density_packet_product_zero_of_small_count [DecidableEq ι]
    (S a b) (ha : 0 < a) (hab : a < b)
    (m r D) (hr : 1 ≤ r) (hD : 1 ≤ D) (hSD : S.card ≤ D)
    (hSr : S.card < r) (p) (B : ι → Fin r → ℝ) :
    densityPacketAction a b m r D (fun z ε => ∏ i ∈ S, localDensityReset a b r z ε p B i) = 0 := by
  rw [density_packet_product_exact S a b ha hab m r D hr hD hSD p B,
    Finset.powersetCard_eq_empty.mpr hSr]
  simp

/-- The full count selector identity for all counts through m. -/
theorem density_packet_product_count_selector [DecidableEq ι]
    (S a b) (ha : 0 < a) (hab : a < b)
    (m r D) (hr : 1 ≤ r) (hD : 1 ≤ D) (hSD : S.card ≤ D)
    (hSm : S.card ≤ m) (p) (B : ι → Fin r → ℝ) :
    densityPacketAction a b m r D (fun z ε => ∏ i ∈ S, localDensityReset a b r z ε p B i) =
      if S.card = r then ∑ U ∈ S.powersetCard r, (∏ i ∈ U, p i) * densitySeparatedSym r B U else 0 := by
  by_cases hSr : r ≤ S.card
  · rw [density_packet_product_exact S a b ha hab m r D hr hD hSD p B,
      densityCountCoefficient_exact a b ha hab m r S.card hr hSr hSm]
    simp
  · rw [density_packet_product_zero_of_small_count S a b ha hab m r D hr hD hSD (by omega) p B,
      if_neg (by omega)]

def densityPacketAtom (a b m r D)
    (j : Fin (m + r + 1) × (Fin r → Fin (derivativeOrder D + 1))) :=
  (exteriorNode a b _ j.1, fun l => lobattoNode _ (j.2 l))

def densityPacketWeight (a b m r D)
    (j : Fin (m + r + 1) × (Fin r → Fin _)) :=
  densityPacketPrefactor a b r * exteriorWeight a b _ j.1 *
    ∏ l, densityDerivativeWeight D (j.2 l)

/-- Gamma_{r,m} as an actual finite signed measure on density marks. -/
def densityPacketSignedRule (a b m r D) :=
  atomicSignedRule (densityPacketAtom a b m r D) (densityPacketWeight a b m r D)

theorem densityPacketAtom_mem (a b) (hab : a ≤ b) (m r D j) :
    (densityPacketAtom a b m r D j).1 ∈ Icc a b ∧
      ∀ l, |(densityPacketAtom a b m r D j).2 l| ≤ 1 := by
  constructor
  · exact exteriorNode_mem a b hab _ j.1
  · intro l
    exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem densityPacketWeight_variation (a b) (ha : 0 < a) (hab : a < b)
    (m r D) (hr : 1 ≤ r) :
    ∑ j : Fin _ × (Fin r → Fin _),
      |densityPacketWeight a b m r D j| =
      |densityPacketPrefactor a b r| *
        Real.cosh ((m + r : ℕ) * exteriorTau ((a + b) / (b - a))) * derivativeOrder D ^ r := by
  simp only [densityPacketWeight, abs_mul, Finset.abs_prod, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, (by
    rw [← Fintype.prod_sum fun _l j =>
      |densityDerivativeWeight D j|]
    have densityDerivativeWeight_variation : ∑ j : Fin _, |densityDerivativeWeight D j| = derivativeOrder D := lobatto_derivative_rule_variation _
    simp [densityDerivativeWeight_variation] : ∑ h : Fin r → Fin _, ∏ l, |densityDerivativeWeight D (h l)| =
    derivativeOrder D ^ r)]
  rw [← Finset.sum_mul, ← Finset.mul_sum, exterior_rule_variation a b ha hab _ (by omega)]

/-- The actual packet has cost C^r D^r exp(m tau), with an explicit C
depending only on the fixed density interval. -/
theorem densityPacketSignedRule_exponential_cost (a b) (ha : 0 < a) (hab : a < b)
    (m r D) (hr : 1 ≤ r) (hD : 1 ≤ D) :
    ((densityPacketSignedRule a b m r D).variation univ).toReal ≤
      (Real.exp (1 + exteriorTau ((a + b) / (b - a))) * |b / densityMargin a b 0|) ^ r *
        D ^ r * Real.exp (m * exteriorTau ((a + b) / (b - a))) := by
  apply ((by
    apply (atomicSignedRule_totalVariation_le _ _).trans
    rw [densityPacketWeight_variation a b ha hab m r D hr]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((by
        constructor
        · exact lobatto_derivative_rule_variation _
        · exact_mod_cast (derivativeOrder_bounds D hD).1 : ∑ i : Fin (derivativeOrder D + 1), |lobattoDerivativeWeight _ i| =
        derivativeOrder D ∧ (derivativeOrder D : ℝ) ≤ D)).2 r)
      (by positivity) : ((densityPacketSignedRule a b m r D).variation univ).toReal ≤
    |densityPacketPrefactor a b r| *
      Real.cosh ((m + r : ℕ) * exteriorTau ((a + b) / (b - a))) * D ^ r)).trans
  calc
    _ ≤ Real.exp r * |b / densityMargin a b 0| ^ r *
        Real.exp ((m + r : ℕ) * exteriorTau ((a + b) / (b - a))) * D ^ r := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul ((by
        unfold densityPacketPrefactor
        rw [abs_mul, abs_pow, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg r) r)
          (by positivity))) (by
    rw [← exterior_rule_variation a b ha hab _ (by omega)]
    exact exterior_rule_variation_le_exp a b ha hab _ (by omega)) (by positivity)
        (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have heq : Real.exp r *
          Real.exp ((m + r : ℕ) * exteriorTau ((a + b) / (b - a))) =
          Real.exp (r * (1 + exteriorTau ((a + b) / (b - a)))) *
            Real.exp (m * exteriorTau ((a + b) / (b - a))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        grind
      grind

theorem densitySeparatedSym_abs_le_one [DecidableEq ι]
    (r B) (S : Finset ι) (hS : S.card = r)
    (hB : ∀ i ∈ S, ∀ l, |B i l| ≤ 1) : |densitySeparatedSym r B S| ≤ 1 := by
  classical
  rw [densitySeparatedSym_eq_permutation_average r B S (Fintype.equivFinOfCardEq (by simp_all)).symm, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < r.factorial)]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm _, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (by simp) fun i _ => hB _ (by simp) _).trans_eq
        (by simp)
    _ = _ := by simp [Fintype.card_perm]
end

/-- The support of the paper's three-point response law. -/
def ternaryValue (a : ℝ) : Fin 3 → ℝ := ![-a, 0, a]

/-- The three probability masses; positivity is proved separately. -/
def ternaryMass (a f V : ℝ) : Fin 3 → ℝ :=
  ![(V + f ^ 2 - a * f) / (2 * a ^ 2),
    1 - (V + f ^ 2) / a ^ 2,
    (V + f ^ 2 + a * f) / (2 * a ^ 2)]

/-- Integration against the finite response law. -/
def ternaryExpectation (a f V) (g : ℝ → ℝ) :=
  ∑ y : Fin 3, ternaryMass a f V y * g (ternaryValue a y)

theorem ternary_normalized (a f V) (ha : a ≠ 0) :
    ∑ y : Fin 3, ternaryMass a f V y = 1 := by
  simp [Fin.sum_univ_succ, ternaryMass]
  ring

theorem ternary_mean (a f V) (ha : a ≠ 0) :
    ternaryExpectation a f V id = f := by
  simp [ternaryExpectation, Fin.sum_univ_succ, ternaryMass, ternaryValue]
  grind

theorem ternary_variance (a f V) (ha : a ≠ 0) :
    ternaryExpectation a f V (fun y => (y - f) ^ 2) = V := by
  simp [ternaryExpectation, Fin.sum_univ_succ, ternaryMass, ternaryValue]
  grind

/-- The exact centered fourth moment appearing in the paper. -/
theorem ternary_fourth_central_moment (a f V) (ha : a ≠ 0) :
    ternaryExpectation a f V (fun y => (y - f) ^ 4) =
      a ^ 2 * V + (6 * V - 3 * a ^ 2) * f ^ 2 + 3 * f ^ 4 := by
  simp [ternaryExpectation, Fin.sum_univ_succ, ternaryMass, ternaryValue]
  grind

/-- Explicit sufficient conditions for all masses to be strictly positive. -/
theorem ternary_mass_positive (a f V) (ha : 0 < a)
    (hupper : V + f ^ 2 < a ^ 2)
    (hlower : a * |f| < V + f ^ 2) :
    ∀ y, 0 < ternaryMass a f V y := by
  have hleft := mul_le_mul_of_nonneg_left (le_abs_self f) ha.le
  have hright : -a * f ≤ a * |f| := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs f) ha.le
    nlinarith
  intro y
  fin_cases y
  · exact div_pos (by linarith) (by positivity)
  · exact sub_pos.mpr ((div_lt_one (sq_pos_of_pos ha)).mpr hupper)
  · exact div_pos (by linarith) (by positivity)

/-- Every nonnegative normalized mass is at most one. -/
theorem ternary_mass_le_one (a f V) (ha : a ≠ 0)
    (hnonneg : ∀ y, 0 ≤ ternaryMass a f V y) (y) :
    ternaryMass a f V y ≤ 1 := by
  rw [← ternary_normalized a f V ha]
  exact Finset.single_le_sum (by grind) (Finset.mem_univ y)

/-- All response constraints hold uniformly in a rectangular neighborhood
of an interior zero-regression law, exactly as in Section 6.1. -/
theorem ternary_admissible_neighborhood (a v vMinus vPlus C4)
    (ha : 0 < a) (hv : 0 < v) (hva : v < a ^ 2)
    (hvMinus : vMinus < v) (hvPlus : v < vPlus) (hC4 : a ^ 2 * v < C4) :
    ∃ ρ c, 0 < ρ ∧ 0 < c ∧
      ∀ f V, |f| ≤ ρ → |V - v| ≤ ρ →
        vMinus < V ∧ V < vPlus ∧
        (∀ y, c ≤ ternaryMass a f V y) ∧
        ternaryExpectation a f V (fun y => (y - f) ^ 4) ≤ C4 := by
  let p := v / (2 * a ^ 2)
  let q := 1 - v / a ^ 2
  let c := min p q / 2
  have hp : 0 < p := by positivity
  have hq : 0 < q := sub_pos.mpr ((div_lt_one (sq_pos_of_pos ha)).mpr hva)
  have hcp : c < p := by grind
  have hmass0 : ∀ y : Fin 3, c < ternaryMass a 0 v y := by
    intro y
    fin_cases y
    · simpa [ternaryMass] using hcp
    · simpa [ternaryMass] using by grind
    · simpa [ternaryMass] using hcp
  have hmassCont : ∀ y : Fin 3,
      Continuous fun x : ℝ × ℝ => ternaryMass a x.1 x.2 y := by
    intro y
    fin_cases y <;> simp [ternaryMass] <;> fun_prop
  have hmassEvent : ∀ᶠ x : ℝ × ℝ in nhds (0, v),
      ∀ y : Fin 3, c < ternaryMass a x.1 x.2 y := Filter.eventually_all.mpr fun y =>
      continuousAt_const.eventually_lt (by fun_prop) (hmass0 y)
  have hVMinus : ∀ᶠ x : ℝ × ℝ in nhds (0, v), vMinus < x.2 :=
    continuousAt_const.eventually_lt continuous_snd.continuousAt hvMinus
  have hVPlus : ∀ᶠ x : ℝ × ℝ in nhds (0, v), x.2 < vPlus :=
    continuous_snd.continuousAt.eventually_lt continuousAt_const hvPlus
  have hfourthCont : Continuous fun x : ℝ × ℝ =>
      a ^ 2 * x.2 + (6 * x.2 - 3 * a ^ 2) * x.1 ^ 2 + 3 * x.1 ^ 4 := by
    fun_prop
  have hfourth : ∀ᶠ x : ℝ × ℝ in nhds (0, v),
      a ^ 2 * x.2 + (6 * x.2 - 3 * a ^ 2) * x.1 ^ 2 + 3 * x.1 ^ 4 < C4 := by
    apply hfourthCont.continuousAt.eventually_lt continuousAt_const
    linarith
  have hevent : ∀ᶠ x : ℝ × ℝ in nhds (0, v),
      vMinus < x.2 ∧ x.2 < vPlus ∧
      (∀ y : Fin 3, c < ternaryMass a x.1 x.2 y) ∧
      a ^ 2 * x.2 + (6 * x.2 - 3 * a ^ 2) * x.1 ^ 2 + 3 * x.1 ^ 4 < C4 := by
    simp_all
  obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff.mp hevent
  use ε / 2, c, by positivity, by positivity
  intro f V hf hV
  have hdist : dist (f, V) (0, v) < ε := by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    grind
  have hm := hbound hdist
  grind [ternary_fourth_central_moment]

/-- The mass derivative in the variance direction. -/
def ternaryVarianceDerivative (a : ℝ) : Fin 3 → ℝ :=
  ![1 / (2 * a ^ 2), -1 / a ^ 2, 1 / (2 * a ^ 2)]

/-- The mass derivative in the regression direction. -/
def ternaryMeanDerivative (a f : ℝ) : Fin 3 → ℝ :=
  ![(2 * f - a) / (2 * a ^ 2), -(2 * f) / a ^ 2,
    (2 * f + a) / (2 * a ^ 2)]

/-- The second mass derivative in the regression direction. -/
def ternaryMeanSecondDerivative (a : ℝ) : Fin 3 → ℝ :=
  ![1 / a ^ 2, -2 / a ^ 2, 1 / a ^ 2]

/-- The displayed regression derivative is the actual derivative. -/
theorem ternary_hasDerivAt_mean (a f V y) :
    HasDerivAt (fun g => ternaryMass a g V y) (ternaryMeanDerivative a f y) f := by
  fin_cases y
  · change HasDerivAt _
      ((2 * f - a) / (2 * a ^ 2)) f
    exact ((((hasDerivAt_const f V).add ((hasDerivAt_id f).pow 2)).sub
      ((hasDerivAt_const f a).mul (hasDerivAt_id f))).div_const
      _).congr_deriv (by simp)
  · change HasDerivAt _ (-(2 * f) / a ^ 2) f
    exact ((hasDerivAt_const f _).sub
      (((hasDerivAt_const f V).add ((hasDerivAt_id f).pow 2)).div_const
      _)).congr_deriv (by grind)
  · change HasDerivAt _
      ((2 * f + a) / (2 * a ^ 2)) f
    exact ((((hasDerivAt_const f V).add ((hasDerivAt_id f).pow 2)).add
      ((hasDerivAt_const f a).mul (hasDerivAt_id f))).div_const
      _).congr_deriv (by simp)

/-- The displayed second regression derivative is the actual derivative. -/
theorem ternary_hasDerivAt_mean_derivative (a f y) :
    HasDerivAt (fun g => ternaryMeanDerivative a g y)
      (ternaryMeanSecondDerivative a y) f := by
  fin_cases y
  · change HasDerivAt _ (1 / a ^ 2) f
    exact ((((hasDerivAt_id f).const_mul 2).sub_const a).div_const
      _).congr_deriv (by ring)
  · change HasDerivAt _ (-2 / a ^ 2) f
    exact (((hasDerivAt_id f).const_mul 2).neg.div_const
      _).congr_deriv (by ring)
  · change HasDerivAt _ (1 / a ^ 2) f
    exact ((((hasDerivAt_id f).const_mul 2).add_const a).div_const
      _).congr_deriv (by ring)

/-- The exact heat identity for the quadratic masses. -/
theorem ternary_heat_identity (a y) :
    ternaryMeanSecondDerivative a y = 2 * ternaryVarianceDerivative a y := by
  fin_cases y <;> simp [ternaryMeanSecondDerivative, ternaryVarianceDerivative] <;> ring

end NearlyMinimax
