module

public import NearlyMinimax.Risk

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NearlyMinimax

section
/-!
# Residual projection algebra

The deterministic matrix identities and expectation calculation behind
Lemma `projection-upper`.  These statements permit rank deficient design
matrices: only the symmetric idempotent residual matrix is required.
-/

set_option backward.isDefEq.respectTransparency false

section
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} (A : Matrix ι ι ℝ)
  (hsym : Aᵀ = A) (hidem : A * A = A) {f q : ι → ℝ} (hq : A *ᵥ q = 0) (x : ι → ℝ)

/-- Squared Euclidean length, independent of the sup norm on function spaces. -/
def projectionEnergy : ℝ := x ⬝ᵥ x

/-- The residual quadratic numerator. -/
def projectionQuadratic : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

/-- The residual variance estimator before clipping. -/
def projectionEstimator : ℝ :=
  projectionQuadratic A x / A.trace

theorem projectionEnergy_nonneg :
    0 ≤ projectionEnergy x := by
  unfold projectionEnergy dotProduct
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

include hsym hidem

variable {A}

/-- The Frobenius square of a symmetric projection equals its trace. -/
theorem projection_sum_squares_eq_trace :
    (∑ i, ∑ j, A i j ^ 2) = A.trace := by
  trans (A * A).trace
  · unfold trace diag
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_apply]
    apply Finset.sum_congr rfl
    intro j hj
    have hs : A j i = A i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hsym
    grind
  rw [hidem]

/-- For a symmetric idempotent matrix, the quadratic form is precisely
the residual's squared Euclidean length. -/
theorem projection_quadratic_eq_energy :
    projectionQuadratic A f = projectionEnergy (A *ᵥ f) := by
  unfold projectionQuadratic projectionEnergy
  symm
  rw [dotProduct_mulVec, ← mulVec_transpose, hsym, mulVec_mulVec, hidem, dotProduct_comm]

/-- A symmetric projection cannot increase Euclidean length. -/
theorem projection_energy_le :
    projectionEnergy (A *ᵥ f) ≤ projectionEnergy f := by
  have horth : (A *ᵥ f) ⬝ᵥ (f - A *ᵥ f) = 0 := by
    rw [dotProduct_sub]
    have h := projection_quadratic_eq_energy hsym hidem (f := f)
    unfold projectionQuadratic projectionEnergy at h
    rw [dotProduct_comm, h, sub_self]
  have hpos := projectionEnergy_nonneg (f - A *ᵥ f)
  have hdecomp : projectionEnergy f = projectionEnergy (A *ᵥ f) +
      projectionEnergy (f - A *ᵥ f) := by
    have hid : f = A *ᵥ f + (f - A *ᵥ f) := by abel
    conv_lhs => rw [hid]
    unfold projectionEnergy
    rw [dotProduct_add, add_dotProduct, add_dotProduct, horth,
      dotProduct_comm (f - A *ᵥ f) (A *ᵥ f), horth]
    ring
  linarith

include hq

/-- A pointwise polynomial approximation of size `b` bounds the total
residual squared error by the sample size multiplied by `b²`. -/
theorem projection_approximation_bound
    {b : ℝ} (hb : 0 ≤ b)
    (happrox : ∀ i, |f i - q i| ≤ b) :
    projectionEnergy (A *ᵥ f) ≤ Fintype.card ι * b ^ 2 := by
  have projection_residual_minimality :
      projectionEnergy (A *ᵥ f) ≤ projectionEnergy (f - q) := by
    have hAq : A *ᵥ (f - q) = A *ᵥ f := by rw [mulVec_sub, hq, sub_zero]
    rw [← hAq]
    exact projection_energy_le hsym hidem
  apply projection_residual_minimality.trans
  unfold projectionEnergy dotProduct
  trans ∑ _i : ι, b ^ 2
  · apply Finset.sum_le_sum
    intro i hi
    have hs := (sq_le_sq₀ (abs_nonneg _) hb).mpr (happrox i)
    rw [sq_abs] at hs
    simpa only [Pi.sub_apply, pow_two] using hs
  simp

omit hidem hq

/-- Quadratic expansion separates approximation bias, the linear noise
term, and the centered noise quadratic form. -/
theorem projection_quadratic_add (ε : ι → ℝ) :
    projectionQuadratic A (f + ε) = projectionQuadratic A f +
      2 * ((A *ᵥ f) ⬝ᵥ ε) + projectionQuadratic A ε := by
  unfold projectionQuadratic
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
  have hcross : f ⬝ᵥ (A *ᵥ ε) = (A *ᵥ f) ⬝ᵥ ε := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym]
  rw [hcross, dotProduct_comm ε (A *ᵥ f)]
  ring

omit hsym

/-- Entrywise expansion of the actual quadratic form. -/
theorem projection_quadratic_sum :
    projectionQuadratic A x = ∑ i, ∑ j, A i j * x i * x j := by
  unfold projectionQuadratic mulVec dotProduct
  simp_rw [Finset.mul_sum]
  grind

/-- Finite quadratic noise forms are integrable under coordinate `L²` bounds. -/
theorem projection_quadratic_integrable
    {ε : Ω → ι → ℝ}
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ) :
    Integrable (fun ω => projectionQuadratic A (ε ω)) μ := by
  simp_rw [projection_quadratic_sum]
  apply integrable_finset_sum
  intro i hi
  apply integrable_finset_sum
  intro j hj
  convert ((hε i).integrable_mul (hε j)).const_mul (A i j) using 1
  funext ω
  simp [mul_assoc]

end

section
variable {ι κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {P : Matrix ι ι ℝ}
  [MeasurableSpace Ω] {μ : Measure Ω} (x : ι → ℝ) {A : Matrix ι ι ℝ} {ε : Ω → ι → ℝ}
  {V : ℝ} (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
  (hcov : ∀ i j, (∫ ω, ε ω i * ε ω j ∂μ) = if i = j then V else 0)
include hε hcov in
/-- The expected noise quadratic form is variance times trace.  The
hypothesis gives ordinary coordinate second moments, not a conclusion
about the quadratic form. -/
theorem projection_noise_expectation :
    (∫ ω, projectionQuadratic A (ε ω) ∂μ) = V * A.trace := by
  have hij (i j : ι) : Integrable (fun ω => A i j * ε ω i * ε ω j) μ := by
    convert ((hε i).integrable_mul (hε j)).const_mul (A i j) using 1
    funext ω
    simp [mul_assoc]
  simp_rw [projection_quadratic_sum]
  rw [integral_finset_sum Finset.univ (fun i _ => integrable_finset_sum _ (fun j _ => hij i j))]
  simp_rw [integral_finset_sum Finset.univ (fun j _ => hij _ j), mul_assoc,
    integral_const_mul, hcov, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold trace diag
  rw [Finset.mul_sum]
  grind

/-- Centered coordinate noise has zero expectation in every linear form. -/
theorem projection_linear_noise_expectation {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : ι → ℝ} {ε : Ω → ι → ℝ}
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hmean : ∀ i, (∫ ω, ε ω i ∂μ) = 0) :
    (∫ ω, x ⬝ᵥ ε ω ∂μ) = 0 := by
  unfold dotProduct
  rw [integral_finset_sum Finset.univ (fun i _ =>
    ((hε i).integrable (by norm_num)).const_mul (x i))]
  simp_rw [integral_const_mul, hmean, mul_zero]
  simp

/-- Independence and centered errors imply the coordinate covariance
identities used by the quadratic expectation theorem. -/
theorem projection_coordinate_covariance
    [IsProbabilityMeasure μ]
    {ε : Ω → ι → ℝ} {V : ℝ}
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hind : iIndepFun (fun i ω => ε ω i) μ)
    (hmean : ∀ i, (∫ ω, ε ω i ∂μ) = 0)
    (hsecond : ∀ i, (∫ ω, (ε ω i) ^ 2 ∂μ) = V) :
    ∀ i j, (∫ ω, ε ω i * ε ω j ∂μ) = if i = j then V else 0 := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [← pow_two]
    exact hsecond i
  · simp only [if_neg hij]
    simpa only [Pi.mul_apply, hmean, mul_zero] using (hind.indepFun hij).integral_mul_eq_mul_integral
        (hε i).aestronglyMeasurable (hε j).aestronglyMeasurable

/-- Bias–variance decomposition for an estimator under a probability law. -/
theorem projection_mse_decomposition
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {V : ℝ}
    (hX : MemLp X 2 μ) :
    (∫ ω, (X ω - V) ^ 2 ∂μ) = variance X μ + ((∫ ω, X ω ∂μ) - V) ^ 2 := by
  have hvar := variance_eq_sub (hX.sub (memLp_const V))
  change variance (fun ω => X ω - V) μ =
    (∫ ω, (X ω - V) ^ 2 ∂μ) - (∫ ω, X ω - V ∂μ) ^ 2 at hvar
  have hmean : (∫ ω, X ω - V ∂μ) = (∫ ω, X ω ∂μ) - V := by
    rw [integral_sub (hX.integrable (by norm_num)) (integrable_const V)]
    simp
  rw [variance_sub_const hX.aestronglyMeasurable V, hmean] at hvar
  linarith

/-- An idempotent real matrix has trace equal to the dimension of its
range, including all rank deficient cases. -/
theorem projection_trace_eq_rank
    (hidem : A * A = A) : A.trace = A.rank := by
  have hp := (LinearMap.isProj_range_iff_isIdempotentElem A.mulVecLin).mpr (by
      change A.mulVecLin ∘ₗ A.mulVecLin = A.mulVecLin
      rw [← mulVecLin_mul, hidem])
  have ht := hp.trace
  change LinearMap.trace ℝ (ι → ℝ) A.mulVecLin = (A.rank : ℝ) at ht
  rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq] at ht
  exact ht

/-- The complementary residual of a symmetric idempotent fit is itself
symmetric and idempotent. -/
theorem projection_complement
    (hsym : Pᵀ = P) (hidem : P * P = P) :
    (1 - P)ᵀ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P := by
  constructor
  · simp [*]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hidem]
    abel

end

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {A : Matrix ι ι ℝ} (hsym : Aᵀ = A) (hidem : A * A = A)
  (hd : 0 < A.trace) {f : ι → ℝ} {ε : Ω → ι → ℝ} {V C : ℝ} {c : ι → ℝ}
  (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ) (hmean : ∀ i, (∫ ω, ε ω i ∂μ) = 0)
  (hsecond : ∀ i j, (∫ ω, ε ω i * ε ω j ∂μ) = if i = j then V else 0)
  (hproducts : ∀ i j, MemLp (fun ω => ε ω i * ε ω j) 2 μ)
  (hcov : ∀ i j k l,
      covariance (fun ω => ε ω i * ε ω j) (fun ω => ε ω k * ε ω l) μ =
        (if i = k ∧ j = l then (if i = j then c i else V ^ 2) else 0) +
        (if i = l ∧ j = k ∧ i ≠ j then V ^ 2 else 0)) (hc : ∀ i, c i ≤ C)
  (hV : 2 * V ^ 2 ≤ C)
include hsym hproducts hcov

/-- Expanding a quadratic-form variance against the coordinate product
covariances gives the usual diagonal-plus-off-diagonal formula.  The
covariance hypotheses are the primitive four-coordinate moment rules
that independent centered errors satisfy. -/
theorem projection_quadratic_variance_from_product_covariances :
    variance (fun ω => projectionQuadratic A (ε ω)) μ =
      ∑ i, ∑ j, A i j ^ 2 * (if i = j then c i else 2 * V ^ 2) := by
  have hexp : (fun ω => projectionQuadratic A (ε ω)) =
      (fun ω => ∑ p : ι × ι, A p.1 p.2 * (ε ω p.1 * ε ω p.2)) := by
    funext ω
    rw [Fintype.sum_prod_type, projection_quadratic_sum]
    ring
  rw [hexp, variance_fun_sum (fun (p : ι × ι) => (hproducts p.1 p.2).const_mul (A p.1 p.2))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fintype.sum_prod_type]
  have hs : A j i = A i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hsym
  simp only [ite_and, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hs]
  by_cases hij : i = j
  · simp [hij, Finset.sum_ite_irrel, Finset.sum_ite_eq, pow_two]
    ring
  · simp [hij, Finset.sum_ite_irrel, Finset.sum_ite_eq, pow_two]
    ring

include hidem hc hV

omit hsym hidem hproducts hcov hc hV

/-- Square integrability of every coordinate product suffices for
square integrability of the noise quadratic form. -/
theorem projection_quadratic_memLp_two_of_products {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} (A : Matrix ι ι ℝ) {ε : Ω → ι → ℝ}
    (hproducts : ∀ i j, MemLp (fun ω => ε ω i * ε ω j) 2 μ) :
    MemLp (fun ω => projectionQuadratic A (ε ω)) 2 μ := by
  simp_rw [projection_quadratic_sum]
  apply memLp_finset_sum
  intro i hi
  apply memLp_finset_sum
  intro j hj
  simpa only [mul_assoc] using (hproducts i j).const_mul (A i j)

include hsym hidem hd hε hmean hsecond hproducts hcov hc hV in
/-- Combining the quadratic and linear noise terms proves the variance
bound for the actual residual estimator from coordinate second moments
and product covariance identities. -/
theorem projection_estimator_variance_bound :
    variance (fun ω => projectionEstimator A (f + ε ω)) μ ≤
      (2 * C * A.trace + 8 * V * projectionEnergy (A *ᵥ f)) / A.trace ^ 2 := by
  have hlin : MemLp (fun ω => (A *ᵥ f) ⬝ᵥ ε ω) 2 μ := by
    unfold dotProduct
    exact memLp_finset_sum Finset.univ (fun i _ => (hε i).const_mul ((A *ᵥ f) i))
  have hquad := projection_quadratic_memLp_two_of_products A hproducts
  have hlinvar : variance (fun ω => (A *ᵥ f) ⬝ᵥ ε ω) μ =
      V * projectionEnergy (A *ᵥ f) := by
    rw [variance_of_integral_eq_zero hlin.aemeasurable
      (projection_linear_noise_expectation hε hmean)]
    let x := A *ᵥ f
    have hid (v : ι → ℝ) : projectionQuadratic (vecMulVec x x) v = (x ⬝ᵥ v) ^ 2 := by
      unfold projectionQuadratic
      rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_comm v x]
      ring
    have he := projection_noise_expectation (A := vecMulVec x x) hε hsecond
    simp_rw [hid] at he
    simpa only [trace_vecMulVec, projectionEnergy] using he
  let X := fun ω => 2 * ((A *ᵥ f) ⬝ᵥ ε ω)
  let Y := fun ω => projectionQuadratic A (ε ω)
  have hnum : variance (fun ω => X ω + Y ω) μ ≤ 2 * variance X μ + 2 * variance Y μ := by
    have hn := variance_nonneg (fun ω => X ω - Y ω) μ
    rw [variance_fun_sub (hlin.const_mul 2) hquad] at hn
    rw [variance_fun_add (hlin.const_mul 2) hquad]
    linarith
  rw [variance_const_mul, hlinvar] at hnum
  have hqbound : variance (fun ω => projectionQuadratic A (ε ω)) μ ≤ C * A.trace := by
    rw [projection_quadratic_variance_from_product_covariances hsym hproducts hcov,
      ← projection_sum_squares_eq_trace hsym hidem, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hb : (if i = j then c i else 2 * V ^ 2) ≤ C := by
      split_ifs
      · exact hc i
      · exact hV
    nlinarith
  have hsum : MemLp (fun ω => 2 * ((A *ᵥ f) ⬝ᵥ ε ω) + projectionQuadratic A (ε ω)) 2 μ :=
    (hlin.const_mul 2).add hquad
  have hvar : variance (fun ω => projectionEstimator A (f + ε ω)) μ =
      A.trace⁻¹ ^ 2 * variance
        (fun ω => 2 * ((A *ᵥ f) ⬝ᵥ ε ω) + projectionQuadratic A (ε ω)) μ := by
    simp_rw [projectionEstimator, projection_quadratic_add hsym, add_assoc,
      div_eq_mul_inv, mul_comm _ A.trace⁻¹]
    rw [variance_const_mul, variance_const_add hsum.aestronglyMeasurable]
  rw [hvar]
  calc
    _ ≤ A.trace⁻¹ ^ 2 * (2 * C * A.trace + 8 * V * projectionEnergy (A *ᵥ f)) :=
      mul_le_mul_of_nonneg_left (by
        bound) (sq_pos_of_pos (inv_pos.mpr hd)).le
    _ = _ := by ring

/-- The response residual quadratic estimator is square integrable under
coordinate and coordinate-product `L²` assumptions. -/
theorem projection_estimator_memLp_two {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix ι ι ℝ} (hsym : Aᵀ = A) (f : ι → ℝ) {ε : Ω → ι → ℝ}
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hproducts : ∀ i j, MemLp (fun ω => ε ω i * ε ω j) 2 μ) :
    MemLp (fun ω => projectionEstimator A (f + ε ω)) 2 μ := by
  have hlin : MemLp (fun ω => (A *ᵥ f) ⬝ᵥ ε ω) 2 μ := by
    unfold dotProduct
    exact memLp_finset_sum Finset.univ (fun i _ => (hε i).const_mul ((A *ᵥ f) i))
  have hsum : MemLp (fun ω => projectionQuadratic A f +
      2 * ((A *ᵥ f) ⬝ᵥ ε ω) + projectionQuadratic A (ε ω)) 2 μ :=
    ((memLp_const (projectionQuadratic A f)).add (hlin.const_mul 2)).add
      (projection_quadratic_memLp_two_of_products A hproducts)
  simpa only [projectionEstimator, projection_quadratic_add hsym,
    div_eq_mul_inv, mul_comm] using hsum.const_mul A.trace⁻¹

include hsym hidem hd hε hmean hsecond hproducts hcov hc hV

/-- The conditional residual-projection risk bound, proved from
coordinate moments, product covariance rules, and the actual estimator.
The deterministic approximation theorem can now bound the displayed
residual energy uniformly over irregular designs. -/
theorem projection_estimator_mse_bound :
    (∫ ω, (projectionEstimator A (f + ε ω) - V) ^ 2 ∂μ) ≤
      (2 * C * A.trace + 8 * V * projectionEnergy (A *ᵥ f)) / A.trace ^ 2 +
        (projectionEnergy (A *ᵥ f) / A.trace) ^ 2 := by
  have projection_estimator_expectation :
      (∫ ω, projectionEstimator A (f + ε ω) ∂μ) =
        V + projectionEnergy (A *ᵥ f) / A.trace := by
    have hlin : Integrable (fun ω => (A *ᵥ f) ⬝ᵥ ε ω) μ := by
      unfold dotProduct
      apply integrable_finset_sum
      intro i hi
      exact ((hε i).integrable (by norm_num)).const_mul ((A *ᵥ f) i)
    have hsum : Integrable (fun ω => projectionQuadratic A f + 2 * ((A *ᵥ f) ⬝ᵥ ε ω)) μ :=
      (integrable_const (projectionQuadratic A f)).add (hlin.const_mul 2)
    simp_rw [projectionEstimator, projection_quadratic_add hsym]
    rw [integral_div, integral_add hsum (projection_quadratic_integrable hε),
      integral_add (integrable_const (projectionQuadratic A f)) (hlin.const_mul 2), integral_const,
      probReal_univ, one_smul, integral_const_mul,
      projection_linear_noise_expectation hε hmean,
      mul_zero, add_zero, projection_noise_expectation hε hsecond,
      projection_quadratic_eq_energy hsym hidem]
    field_simp
    ring
  rw [projection_mse_decomposition
    (projection_estimator_memLp_two hsym f hε hproducts),
    projection_estimator_expectation,
    add_sub_cancel_left]
  exact add_le_add
    (projection_estimator_variance_bound hsym hidem hd hε hmean hsecond
      hproducts hcov hc hV) le_rfl
end

/-- Matrices use their finite product Borel structure. -/
instance designMatrixMeasurableSpace {ι κ : Type*} : MeasurableSpace (Matrix ι κ ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → κ → ℝ))

instance designMatrixMeasurableAdd {ι κ : Type*} : MeasurableAdd₂ (Matrix ι κ ℝ) :=
  inferInstanceAs (MeasurableAdd₂ (ι → κ → ℝ))

instance designMatrixMeasurableSub {ι κ : Type*} : MeasurableSub₂ (Matrix ι κ ℝ) :=
  inferInstanceAs (MeasurableSub₂ (ι → κ → ℝ))

instance designMatrixBorelSpace {ι κ : Type*} [Fintype ι] [Fintype κ] :
    BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))

/-- An exact Gram–Schmidt projection update.  Real inversion returns
zero at a zero residual, so this also handles dependent columns. -/
def designProjectionUpdate {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  let r := v - P *ᵥ v
  P + (projectionEnergy r)⁻¹ • vecMulVec r r

/-- A rank-safe Gram–Schmidt projection onto a list of design columns. -/
def designListProjection {ι : Type*} [Fintype ι] : List (ι → ℝ) → Matrix ι ι ℝ
  | [] => 0
  | v :: vs => designProjectionUpdate (designListProjection vs) v

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (B : Matrix ι κ ℝ)
  (vs : List (ι → ℝ)) {P : Matrix ι ι ℝ} (hsym : Pᵀ = P) (hidem : P * P = P) (v : ι → ℝ)
include hidem

/-- The new residual is in the kernel of the old projection. -/
theorem design_update_residual_killed :
    P *ᵥ (v - P *ᵥ v) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, hidem, sub_self]

omit hidem
include hsym

omit hsym

/-- The inverse coefficient is correct even when the residual vanishes. -/
theorem design_inverse_energy_identity (e : ℝ) : e⁻¹ * (e⁻¹ * e) = e⁻¹ := by
  field_simp

include hsym hidem

omit hsym hidem

/-- Updating uses only vectors in the existing range and the newly
supplied column, so it preserves membership in their span. -/
theorem design_update_range
    {K : Submodule ℝ (ι → ℝ)}
    (hP : ∀ x, P *ᵥ x ∈ K) (hv : v ∈ K) :
    ∀ x, designProjectionUpdate P v *ᵥ x ∈ K := by
  intro x
  unfold designProjectionUpdate
  rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  exact K.add_mem (hP x) (K.smul_mem _ (K.smul_mem _ (K.sub_mem hv (hP v))))

/-- Span of the supplied design vectors. -/
def designListSpan : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ {v | v ∈ vs}

/-- The recursively constructed matrix is the genuine orthogonal
projection onto the design span, including dependent or zero columns. -/
theorem design_list_projection_spec :
    (designListProjection vs)ᵀ = designListProjection vs ∧
    designListProjection vs * designListProjection vs = designListProjection vs ∧
    (∀ v ∈ vs, designListProjection vs *ᵥ v = v) ∧
    (∀ x, designListProjection vs *ᵥ x ∈ designListSpan vs) := by
  induction vs with
  | nil =>
    refine ⟨rfl, by simp [designListProjection], ?_, ?_⟩
    · simp
    · intro x
      simp [designListProjection]
  | cons v vs ih =>
    obtain ⟨hsym, hidem, hfix, hrange⟩ := ih
    have hspan : designListSpan vs ≤ designListSpan (v :: vs) := by
      apply Submodule.span_mono
      grind
    have hvspan : v ∈ designListSpan (v :: vs) :=
      Submodule.subset_span (List.mem_cons_self)
    refine ⟨by
      change (designProjectionUpdate (designListProjection vs) v)ᵀ = designProjectionUpdate (designListProjection vs)
        v
      simp only [designProjectionUpdate, transpose_add, transpose_smul, transpose_vecMulVec, hsym], by
      let P := designListProjection vs
      let r := v - P *ᵥ v
      have hr := design_update_residual_killed hidem v
      have hrr : vecMulVec r r * vecMulVec r r = projectionEnergy r • vecMulVec r r := by
        rw [vecMulVec_mul_vecMulVec]
        ext i j
        simp only [vecMulVec_apply, projectionEnergy, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
        ring
      change (P + (projectionEnergy r)⁻¹ • vecMulVec r r) *
        (P + (projectionEnergy r)⁻¹ • vecMulVec r r) = P + (projectionEnergy r)⁻¹ • vecMulVec r r
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hidem,
        Matrix.mul_smul, mul_vecMulVec, hr, zero_vecMulVec, smul_zero, add_zero, Matrix.smul_mul, vecMulVec_mul, ← mulVec_transpose, hsym, hr, vecMulVec_zero, smul_zero,
        Matrix.smul_mul, Matrix.mul_smul, hrr, smul_smul, smul_smul]
      grind, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with heq | hq
      · subst q
        let P := designListProjection vs
        let r := v - P *ᵥ v
        have hr := design_update_residual_killed hidem v
        have hv : v = P *ᵥ v + r := by grind
        have hd : r ⬝ᵥ v = projectionEnergy r := by
          conv_lhs => rw [hv]
          rw [dotProduct_add, dotProduct_mulVec, ← mulVec_transpose, hsym, hr, zero_dotProduct, zero_add]
          rfl
        change (P + (projectionEnergy r)⁻¹ • vecMulVec r r) *ᵥ v = v
        rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hd, smul_smul]
        by_cases he : projectionEnergy r = 0
        · have hrzero := dotProduct_self_eq_zero.mp he
          rw [hrzero, smul_zero]
          grind
        · rw [inv_mul_cancel₀ he, one_smul]
          exact hv.symm
      · let P := designListProjection vs
        have hq := hfix q hq
        let r := v - P *ᵥ v
        have hr := design_update_residual_killed hidem v
        have hd : r ⬝ᵥ q = 0 := by
          trans r ⬝ᵥ (P *ᵥ q)
          · rw [hq]
          trans (P *ᵥ r) ⬝ᵥ q
          · rw [dotProduct_mulVec, ← mulVec_transpose, hsym]
          rw [hr, zero_dotProduct]
        change (P + (projectionEnergy r)⁻¹ • vecMulVec r r) *ᵥ q = q
        rw [add_mulVec, hq, smul_mulVec, vecMulVec_mulVec, hd, MulOpposite.op_zero,
          zero_smul, smul_zero, add_zero]
    · exact design_update_range v (fun x => hspan (hrange x)) hvspan

/-- A canonical exact empirical projection constructed by rank-safe
Gram–Schmidt on the design columns. -/
def empiricalDesignProjection : Matrix ι ι ℝ :=
  designListProjection (Finset.univ.toList.map B.col)

/-- The vector span used by the construction is precisely the design
matrix's column range. -/
theorem empirical_design_span :
    designListSpan (Finset.univ.toList.map B.col) = LinearMap.range B.mulVecLin := by
  rw [Matrix.range_mulVecLin]
  unfold designListSpan
  congr 1
  ext v
  simp

/-- The measurable construction has all the algebraic projection
properties, and its range is exactly the design column range. -/
theorem empirical_design_projection_spec :
    (empiricalDesignProjection B)ᵀ = empiricalDesignProjection B ∧
    empiricalDesignProjection B * empiricalDesignProjection B = empiricalDesignProjection B ∧
    LinearMap.range (empiricalDesignProjection B).mulVecLin = LinearMap.range B.mulVecLin := by
  obtain ⟨hsym, hidem, hfix, hrange⟩ :=
    design_list_projection_spec (Finset.univ.toList.map B.col)
  refine ⟨hsym, hidem, le_antisymm ?_ ?_⟩
  · intro v hv
    rcases hv with ⟨x, rfl⟩
    rw [← empirical_design_span]
    exact hrange x
  · rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro v ⟨j, rfl⟩
    exact ⟨B.col j, hfix (B.col j) (List.mem_map.mpr ⟨j, by simp, rfl⟩)⟩

end

/-- The exact residual retains at least sample size minus design-column
count degrees of freedom even if the design matrix is rank deficient. -/
theorem empirical_design_residual_degrees {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (B : Matrix ι κ ℝ) :
    (Fintype.card ι : ℝ) - Fintype.card κ ≤ (1 - empiricalDesignProjection B).trace := by
  have hs := empirical_design_projection_spec B
  have hrreal : ((empiricalDesignProjection B).rank : ℝ) ≤ Fintype.card κ := by exact_mod_cast (Submodule.finrank_mono hs.2.2.le).trans B.rank_le_card_width
  rw [trace_sub, trace_one, projection_trace_eq_rank hs.2.1]
  linarith

section
variable {X ι κ : Type*} [MeasurableSpace X] [Fintype ι] {P : X → Matrix ι ι ℝ}
  {v : X → ι → ℝ} (hP : Measurable P) (hv : Measurable v)
include hP hv

/-- Rank-safe Gram–Schmidt is Borel at a vanishing residual: its scalar
inverse is the measurable real inverse, including its value zero at zero. -/
theorem design_update_measurable :
    Measurable (fun x => designProjectionUpdate (P x) (v x)) := by
  have hr :=
    hv.sub (show Measurable (fun x => P x *ᵥ v x) by fun_prop)
  have he : Measurable (fun x => projectionEnergy ((fun x => v x - P x *ᵥ v x) x)) := by
    unfold projectionEnergy dotProduct
    fun_prop
  refine hP.add (he.inv.smul ?_)
  fun_prop

omit hP hv

/-- A finite sequence of measurable design columns produces a
measurable orthogonal projection without any constant-rank restriction. -/
theorem design_list_projection_measurable
    {vs : List κ} {v : κ → X → ι → ℝ}
    (hv : ∀ j, Measurable (v j)) :
    Measurable (fun x => designListProjection (vs.map (fun j => v j x))) := by
  induction vs with
  | nil => exact measurable_const
  | cons j vs ih =>
    exact design_update_measurable ih (hv j)

/-- The corresponding real-valued residual estimator is Borel as a
function of both the design and response data, at every design rank. -/
theorem empirical_residual_estimator_measurable
    [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : X → Matrix ι κ ℝ) (Y : X → ι → ℝ) (hB : Measurable B) (hY : Measurable Y) :
    Measurable (fun x => projectionEstimator (1 - empiricalDesignProjection (B x)) (Y x)) := by
  let A := fun x => 1 - empiricalDesignProjection (B x)
  have hA : Measurable A := measurable_const.sub (by
      apply design_list_projection_measurable
      intro j
      apply measurable_pi_iff.mpr
      intro i
      measurability)
  have hnum : Measurable (fun x => projectionQuadratic (A x) (Y x)) := by
    unfold projectionQuadratic dotProduct
    fun_prop
  have htrace : Measurable (fun x => (A x).trace) := by
    fun_prop
  exact hnum.div htrace

end

section
variable {d : ℕ} {x : Covariate d}

theorem euclideanNorm_eq_sqrt_energy :
    euclideanNorm x = Real.sqrt (projectionEnergy x) := by
  simp only [euclideanNorm, projectionEnergy, dotProduct, pow_two]

theorem euclideanNorm_pos_of_ne_zero (hx : x ≠ 0) :
    0 < euclideanNorm x := by
  have hnonneg : 0 ≤ euclideanNorm x := by unfold euclideanNorm; positivity
  have hne : euclideanNorm x ≠ 0 := fun hz => hx ((show euclideanNorm x = 0 ↔ x = 0 by
      rw [euclideanNorm_eq_sqrt_energy, Real.sqrt_eq_zero (projectionEnergy_nonneg x)]
      exact dotProduct_self_eq_zero).mp hz)
  order

end

section
variable {d : ℕ} {C : ModelConstants d} {θ : RegressionParameter d} (hθ : Admissible C θ)
  {U : Set (Covariate d)} (F : Covariate d → ℝ) (ℓ : ℕ) {G : Covariate d → ℝ} (α H : ℝ)
  (hH : 0 ≤ H) (hNorm : holderNorm U F ℓ α ≤ ENNReal.ofReal H) (γ : Fin d → Fin (ℓ + 1))
  (hγ : (∑ i, (γ i).val) ≤ ℓ) (hseminorm : holderSeminorm U G α ≤ ENNReal.ofReal H)
  {x y : Covariate d} (hx : x ∈ U)
include hH hseminorm hx

/-- The model's actual Hölder seminorm gives its pointwise modulus,
using precisely the Euclidean distance in the manuscript. -/
theorem holderSeminorm_pointwise_bound
    (hy : y ∈ U) :
    |G x - G y| ≤ H * euclideanNorm (x - y) ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, abs_zero]
    exact mul_nonneg hH (Real.rpow_nonneg (Real.sqrt_nonneg _) α)
  · have hraw : ENNReal.ofReal
        (|G x - G y| / euclideanNorm (x - y) ^ α) ≤ holderSeminorm U G α := by
      unfold holderSeminorm
      apply le_iSup_of_le (⟨x, hx⟩ : U)
      apply le_iSup_of_le (⟨y, hy⟩ : U)
      bound
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (euclideanNorm_pos_of_ne_zero (sub_ne_zero.mpr hxy)) α)).mp
      ((ENNReal.ofReal_le_ofReal_iff hH).mp (hraw.trans hseminorm))

omit hseminorm
include hNorm hγ

/-- Every mixed partial counted in the model norm has the stated
uniform pointwise bound on the extension domain. -/
theorem holderNorm_derivative_bound :
    |multiPartial F (fun i => (γ i).val) x| ≤ H := by
  have hpoint : ENNReal.ofReal |multiPartial F (fun i => (γ i).val) x| ≤
      derivativeSup U (multiPartial F (fun i => (γ i).val)) := by
    unfold derivativeSup
    exact le_iSup (fun z : U => ENNReal.ofReal |multiPartial F (fun i => (γ i).val) z|) ⟨x, hx⟩
  refine (ENNReal.ofReal_le_ofReal_iff hH).mp ((hpoint.trans ?_).trans hNorm)
  unfold holderNorm
  apply le_trans _ (le_add_right le_rfl)
  have ht := Finset.single_le_sum
    (fun δ (_ : δ ∈ Finset.univ) => (bot_le : (0 : ENNReal) ≤
      if (∑ i, (δ i).val) ≤ ℓ then derivativeSup U (multiPartial F (fun i => (δ i).val)) else 0))
    (Finset.mem_univ γ)
  bound

omit hγ hx

/-- The highest-order mixed partials counted by the model norm inherit
the actual Hölder modulus, without replacing the paper's norm. -/
theorem holderNorm_top_derivative_modulus
    (hγ : (∑ i, (γ i).val) = ℓ)
    (x y : Covariate d) (hx : x ∈ U) (hy : y ∈ U) :
    |multiPartial F (fun i => (γ i).val) x - multiPartial F (fun i => (γ i).val) y| ≤
      H * euclideanNorm (x - y) ^ α := by
  apply holderSeminorm_pointwise_bound α H hH _ hx hy
  apply le_trans _ hNorm
  unfold holderNorm
  apply le_trans _ (le_add_left le_rfl)
  apply le_iSup_of_le γ
  bound

omit hH hNorm

/-- At order zero, the model norm is precisely the function supremum
and its Hölder seminorm. -/
theorem holderNorm_order_zero :
    holderNorm U F 0 α = derivativeSup U F + holderSeminorm U F α := by
  simp [holderNorm, multiPartial, List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)]

include hθ in
/-- The paper's actual admissibility norm bounds the regression values
uniformly on the design cube for every smoothness order. -/
theorem admissible_regression_value_bound
    (hx : x ∈ unitCube d) : |θ.regression x| ≤ C.holderBound := by
  rcases hθ with ⟨_, _, _, _, ⟨F, hcube, _, hNorm⟩, _, _, _⟩
  have multiPartial_zero_index : multiPartial F (fun _ => 0) = F := by
    simp [multiPartial, List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)]
  simpa only [Fin.val_zero, multiPartial_zero_index, hcube x hx] using holderNorm_derivative_bound F C.order C.alpha C.holderBound
      C.holderBound_pos.le hNorm (fun _ => 0) (by simp) (C.cube_subset hx)

/-- A cube of side length `h` has Euclidean diameter at most `sqrt(d) h`. -/
theorem euclideanNorm_le_coordinate_radius
    {h : ℝ} (hh : 0 ≤ h) (hx : ∀ i, |x i| ≤ h) :
    euclideanNorm x ≤ Real.sqrt (d : ℝ) * h := by
  rw [euclideanNorm, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hh, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  trans ∑ _i : Fin d, h ^ 2
  · apply Finset.sum_le_sum
    intro i hi
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hh).mpr (hx i)
  simp

end

section
open MvPolynomial

/-- A rectangular monomial index set; it contains every monomial of
bounded total degree and has `(order+1)^dimension` elements. -/
abbrev PolynomialBox (d ℓ : ℕ) := Fin d → Fin (ℓ + 1)

section
variable {d ℓ : ℕ} {ι : Type*} {P : MvPolynomial (Fin d) ℝ} (hP : P.totalDegree ≤ ℓ)
  (γ : PolynomialBox d ℓ)

def polynomialBoxExponent : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (γ i).val)

@[simp] theorem polynomial_box_exponent_apply {i : Fin d} : polynomialBoxExponent γ i = (γ i).val := rfl

theorem polynomial_box_exponent_injective :
    Function.Injective (polynomialBoxExponent (d := d) (ℓ := ℓ)) := by
  intro γ δ he
  funext i
  apply Fin.ext
  simpa only [polynomial_box_exponent_apply] using congrArg (fun w : Fin d →₀ ℕ => w i) he

include hP

/-- Every bounded-degree polynomial has an exact expansion in the
finite rectangular monomial feature set. -/
theorem polynomial_as_box_sum :
    P = ∑ γ : PolynomialBox d ℓ,
      monomial (polynomialBoxExponent γ) (P.coeff (polynomialBoxExponent γ)) := by
  classical
  apply MvPolynomial.ext
  intro w
  simp only [coeff_sum, coeff_monomial]
  by_cases hw : ∀ i, w i ≤ ℓ
  · let γw : PolynomialBox d ℓ := fun i => ⟨w i, Nat.lt_succ_of_le (hw i)⟩
    have hencode : polynomialBoxExponent γw = w := by
      ext i
      simp only [polynomial_box_exponent_apply, γw]
    have heq : ∀ γ : PolynomialBox d ℓ, polynomialBoxExponent γ = w ↔ γ = γw := by
      intro γ
      rw [← hencode]
      exact ⟨fun h => polynomial_box_exponent_injective h, fun h => congrArg polynomialBoxExponent h⟩
    simp [*]
  · have hz : P.coeff w = 0 := by
      by_contra hn
      exact hw (by
          have hsum := (le_totalDegree (mem_support_iff.mpr hn)).trans hP
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hsum
          intro i
          exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum)
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    grind

/-- Polynomial evaluation is exactly finite feature-vector evaluation. -/
theorem polynomial_box_evaluation
    {x : Covariate d} :
    eval x P = ∑ γ : PolynomialBox d ℓ,
      (P.coeff (polynomialBoxExponent γ)) * ∏ i, (x i) ^ (γ i).val := by
  conv_lhs => rw [polynomial_as_box_sum hP]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro γ hγ
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- The empirical design for cellwise polynomial approximation,
using the actual sample covariates and their actual cell labels. -/
def cellPolynomialDesign {κ : Type*} [DecidableEq κ]
    (cell : ι → κ) (x : ι → Covariate d) : Matrix ι (κ × PolynomialBox d ℓ) ℝ :=
  fun i j => if cell i = j.1 then ∏ r, (x i r) ^ (j.2 r).val else 0

omit hP

end

variable {d ℓ : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (cell : ι → κ) {x : ι → Covariate d} {f : ι → ℝ} {P : κ → MvPolynomial (Fin d) ℝ}
  (hP : ∀ c, (P c).totalDegree ≤ ℓ)
include hP

/-- Every concrete cellwise polynomial fitted by this matrix is killed
by its exact residual projector, including irregular or deficient designs. -/
theorem cell_polynomial_residual_kills :
    (1 - empiricalDesignProjection (cellPolynomialDesign (ℓ := ℓ) cell x)) *ᵥ
      (fun i => eval (x i) (P (cell i))) = 0 := by
  have cell_polynomial_design_evaluation :
      cellPolynomialDesign (ℓ := ℓ) cell x *ᵥ
        (fun j => (P j.1).coeff (polynomialBoxExponent j.2)) =
        fun i => eval (x i) (P (cell i)) := by
    classical
    ext i
    simp only [cellPolynomialDesign, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_eq_single (cell i)]
    · simp only [ite_true]
      rw [polynomial_box_evaluation (hP (cell i))]
      apply Finset.sum_congr rfl
      intro γ hγ
      exact mul_comm _ _
    · intro c hc hne
      simp only [Ne.symm hne, ite_false]
    simp
  have empirical_design_fixes_evaluation
      (B : Matrix ι (κ × (PolynomialBox d ℓ)) ℝ) (a : (κ × (PolynomialBox d ℓ)) → ℝ) :
      empiricalDesignProjection B *ᵥ (B *ᵥ a) = B *ᵥ a := by
    have hs := empirical_design_projection_spec B
    have hq : B *ᵥ a ∈ LinearMap.range (empiricalDesignProjection B).mulVecLin := by
      simp [*]
    rcases hq with ⟨v, hv⟩
    change empiricalDesignProjection B *ᵥ v = B *ᵥ a at hv
    rw [← hv, mulVec_mulVec, hs.2.1]
  rw [← cell_polynomial_design_evaluation, sub_mulVec, one_mulVec,
    empirical_design_fixes_evaluation, sub_self]

/-- A genuine polynomial approximation error controls residual energy;
the fitting and projection steps are proved from matrix evaluation. -/
theorem cell_polynomial_residual_bound
    {b : ℝ} (hb : 0 ≤ b) (herror : ∀ i, |f i - eval (x i) (P (cell i))| ≤ b) :
    projectionEnergy ((1 - empiricalDesignProjection (cellPolynomialDesign (ℓ := ℓ) cell x)) *ᵥ f) ≤
      Fintype.card ι * b ^ 2 := by
  have hs := empirical_design_projection_spec (cellPolynomialDesign (ℓ := ℓ) cell x)
  have hA := projection_complement hs.1 hs.2.1
  exact projection_approximation_bound hA.1 hA.2
    (cell_polynomial_residual_kills cell hP) hb herror

omit hP

/-- The box design has a fixed number of monomial columns per cell. -/
theorem cell_polynomial_residual_degrees :
    (Fintype.card ι : ℝ) - Fintype.card κ * (ℓ + 1 : ℕ) ^ d ≤
      (1 - empiricalDesignProjection (cellPolynomialDesign (ℓ := ℓ) cell x)).trace := by
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow] using
    empirical_design_residual_degrees (cellPolynomialDesign (ℓ := ℓ) cell x)

/-- Monomial evaluation and cell labels give a Borel polynomial design. -/
theorem cell_polynomial_design_measurable {X ι κ : Type*} {d ℓ : ℕ}
    [MeasurableSpace X] [Fintype ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (cell : X → ι → κ) (x : X → ι → Covariate d)
    (hcell : Measurable cell) (hx : Measurable x) :
    Measurable (fun ω => cellPolynomialDesign (ℓ := ℓ) (cell ω) (x ω)) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  apply Measurable.ite (((measurable_pi_apply i).comp hcell) (measurableSet_singleton j.1))
    _ measurable_const
  fun_prop
end

section
variable {d : ℕ} (k : ℕ) (hk : 0 < k) (x : ℝ)

/-- A regular-grid cell index, with the cube's right endpoint assigned
to the last cell. -/
def regularGridIndex : Fin k :=
  ⟨min ⌊(k : ℝ) * x⌋₊ (k - 1), (min_le_right _ _).trans_lt (by omega)⟩

variable {k}

/-- Product cell label of a covariate. -/
def regularGridCell (x : Covariate d) : Fin d → Fin k :=
  fun i => regularGridIndex k hk (x i)

variable (k)

/-- The lower corner of an actual regular-grid cell. -/
def regularGridCorner (c : Fin d → Fin k) : Covariate d :=
  fun i => (c i : ℝ) / k

include hk

variable {k}

/-- The explicit floor-based label and corner have the claimed cell
radius, including observations on the cube's right boundary. -/
theorem regular_grid_index_radius (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |x - (regularGridIndex k hk x : ℝ) / k| ≤ 1 / k := by
  have hkreal : (0 : ℝ) < k := by positivity
  let m := ⌊(k : ℝ) * x⌋₊
  have hfloor := Nat.floor_le (mul_nonneg hkreal.le hx0)
  have hmin : ((min m (k - 1) : ℕ) : ℝ) ≤ m := by bound
  rw [abs_of_nonneg (sub_nonneg.mpr (by
      apply (div_le_iff₀ hkreal).mpr
      change ((min m (k - 1) : ℕ) : ℝ) ≤ x * k
      nlinarith))]
  have hsub : x - (regularGridIndex k hk x : ℝ) / k =
      (x * k - (regularGridIndex k hk x : ℝ)) / k := by field_simp
  rw [hsub]
  apply (div_le_div_iff_of_pos_right hkreal).mpr
  change x * k - ((min m (k - 1) : ℕ) : ℝ) ≤ 1
  by_cases hm : m ≤ k - 1
  · rw [min_eq_left hm]
    have hlt : (k : ℝ) * x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith
  · have hm' : k - 1 ≤ m := by omega
    simp [*]

/-- Every chosen cell corner belongs to the model's design cube. -/
theorem regular_grid_corner_mem_cube (c : Fin d → Fin k) : regularGridCorner k c ∈ unitCube d := by
  intro i
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨div_nonneg (Nat.cast_nonneg _) hkreal.le, ?_⟩
  apply (div_le_iff₀ hkreal).mpr
  simp

/-- The regular-grid radius follows directly from the covariate's cube
membership, with no assumed approximation property. -/
theorem regular_grid_cell_radius
    {x : Covariate d} (hx : x ∈ unitCube d) (i : Fin d) :
    |x i - regularGridCorner k (regularGridCell hk x) i| ≤ 1 / k :=
  regular_grid_index_radius hk (x i) (hx i).1 (hx i).2

theorem regular_grid_cell_measurable :
    Measurable (regularGridCell (d := d) hk) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (show Measurable (regularGridIndex k hk) by
    let f : ℕ → Fin k := fun m => ⟨min m (k - 1), (min_le_right _ _).trans_lt (by omega)⟩
    exact (measurable_of_countable f).comp ((measurable_const.mul measurable_id).nat_floor)).comp (measurable_pi_apply i)

end

section
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {A : Matrix ι ι ℝ} (hsym : Aᵀ = A) (hidem : A * A = A)
  (hn : 0 < Fintype.card ι) (hdegree : (Fintype.card ι : ℝ) / 2 ≤ A.trace)
  (hd : 0 < A.trace) {f : ι → ℝ} {ε : ι → Ω → ℝ} (hind : iIndepFun ε μ)
  (hmeas : ∀ i, AEStronglyMeasurable (ε i) μ) (hmean : ∀ i, (∫ ω, ε i ω ∂μ) = 0)
  {V C₄ : ℝ}
include hind hmeas

/-- Independence factors arbitrary finite lists of coordinate errors,
including repeated indices grouped into their multiplicities. -/
theorem independent_error_list_moment
    (l : List ι) :
    (∫ ω, (l.map (fun i => ε i ω)).prod ∂μ) =
      ∏ i ∈ l.toFinset, ∫ ω, ε i ω ^ l.count i ∂μ := by
  have hid (ω : Ω) : (l.map (fun i => ε i ω)).prod = ∏ i : ι, ε i ω ^ l.count i := by
    rw [Finset.prod_list_map_count]
    apply Finset.prod_subset (Finset.subset_univ l.toFinset)
    intro i hi hin
    rw [List.count_eq_zero.mpr (by simpa using hin), pow_zero]
  simp_rw [hid]
  have hiPow : iIndepFun (fun i ω => ε i ω ^ l.count i) μ :=
    hind.comp (fun i x => x ^ l.count i) (fun i => measurable_id.pow_const _)
  rw [hiPow.integral_fun_prod_eq_prod_integral (fun i => (hmeas i).pow _)]
  symm
  apply Finset.prod_subset (Finset.subset_univ l.toFinset)
  intro i hi hin
  simp only [List.count_eq_zero.mpr (by simpa using hin), pow_zero]
  simp

include hmean

/-- The four-coordinate moment rule behind the variance of a quadratic
form, derived from actual independence and centered errors. -/
theorem independent_error_fourth_product
    (hsecond : ∀ i, (∫ ω, ε i ω ^ 2 ∂μ) = V) {i j k l : ι} :
    (∫ ω, ε i ω * ε j ω * ε k ω * ε l ω ∂μ) =
      if i = j then
        if k = l then (if i = k then (∫ ω, ε i ω ^ 4 ∂μ) else V ^ 2) else 0
      else if i = k ∧ j = l then V ^ 2
      else if i = l ∧ j = k then V ^ 2 else 0 := by
  have he := independent_error_list_moment hind hmeas [i, j, k, l]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at he
  simp_rw [← mul_assoc] at he
  rw [he]
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l <;>
    subst_vars <;>
    simp_all [List.toFinset_cons, List.toFinset_nil, List.count_cons, List.count_nil,
      Finset.prod_insert, Finset.prod_singleton, pow_one, pow_two] <;>
    simp_all [eq_comm, pow_two]
  solve_by_elim

omit hind hmeas hmean

/-- Fourth-integrable coordinate errors have square-integrable products. -/
theorem independent_error_product_memLp_two {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ι → Ω → ℝ}
    (hε : ∀ i, MemLp (ε i) 4 μ) (i j : ι) :
    MemLp (fun ω => ε i ω * ε j ω) 2 μ := by
  letI : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  convert (hε j).mul (r := 2) (hε i) using 1
  funext ω
  simp [mul_comm]

include hind

/-- The actual independent-error covariance rule for quadratic
monomials.  Its diagonal coefficient is the variance of the squared
coordinate error, and both crossing pairs contribute `V²`. -/
theorem independent_error_product_covariance
    (hε : ∀ i, MemLp (ε i) 4 μ)
    (hmean : ∀ i, (∫ ω, ε i ω ∂μ) = 0) {V : ℝ}
    (hsecond : ∀ i, (∫ ω, ε i ω ^ 2 ∂μ) = V) (i j k l : ι) :
    covariance (fun ω => ε i ω * ε j ω) (fun ω => ε k ω * ε l ω) μ =
      (if i = k ∧ j = l then
        (if i = j then (∫ ω, ε i ω ^ 4 ∂μ) - V ^ 2 else V ^ 2) else 0) +
      (if i = l ∧ j = k ∧ i ≠ j then V ^ 2 else 0) := by
  have htwo (i : ι) : MemLp (ε i) 2 μ := (hε i).mono_exponent (by norm_num)
  have hcov := projection_coordinate_covariance htwo hind hmean hsecond
  rw [covariance_eq_sub (independent_error_product_memLp_two hε i j)
    (independent_error_product_memLp_two hε k l)]
  simp only [Pi.mul_apply]
  simp_rw [← mul_assoc]
  rw [independent_error_fourth_product hind (fun i => (hε i).aestronglyMeasurable)
    hmean hsecond, hcov, hcov]
  grind

omit hind
include hsym hidem hd

omit hsym hidem hd

/-- The half-sample degrees-of-freedom calculation in the projection
upper bound, with separate uniform-size and approximation bounds. -/
theorem projection_half_degrees_risk_algebra {n d e b H V C : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hdegree : n / 2 ≤ d)
    (he : 0 ≤ e) (heH : e ≤ n * H ^ 2) (heb : e ≤ n * b ^ 2)
    (hV : 0 ≤ V) (hC : 0 ≤ C) :
    (2 * C * d + 8 * V * e) / d ^ 2 + (e / d) ^ 2 ≤
      (4 * C + 32 * V * H ^ 2) / n + 4 * b ^ 4 := by
  have hnsq : n ^ 2 ≤ 4 * d ^ 2 := by
    have hs := (sq_le_sq₀ hn.le (by positivity : 0 ≤ 2 * d)).mpr (by linarith)
    nlinarith
  have hfirst : 2 * C * n * d ≤ 4 * C * d ^ 2 := by
    have hp := mul_nonneg (mul_nonneg hC hd.le) (by linarith : 0 ≤ 2 * d - n)
    nlinarith
  have hsecond1 : 8 * V * n * e ≤ 8 * V * n ^ 2 * H ^ 2 := by
    have hp := mul_le_mul_of_nonneg_left heH (by positivity : 0 ≤ 8 * V * n)
    nlinarith
  have hsecond2 : 8 * V * n ^ 2 * H ^ 2 ≤ 32 * V * d ^ 2 * H ^ 2 := by
    have hp := mul_le_mul_of_nonneg_left hnsq (by positivity : 0 ≤ 8 * V * H ^ 2)
    nlinarith
  have hesq : e ^ 2 ≤ n ^ 2 * b ^ 4 := by
    have hs := (sq_le_sq₀ he (mul_nonneg hn.le (sq_nonneg b))).mpr heb
    nlinarith
  have hthird1 : n * e ^ 2 ≤ n * n ^ 2 * b ^ 4 := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hesq hn.le
  have hlhs : (2 * C * d + 8 * V * e) / d ^ 2 + (e / d) ^ 2 =
      (2 * C * d + 8 * V * e + e ^ 2) / d ^ 2 := by
    grind
  have hrhs : (4 * C + 32 * V * H ^ 2) / n + 4 * b ^ 4 =
      (4 * C + 32 * V * H ^ 2 + 4 * b ^ 4 * n) / n := by
    field_simp
  rw [hlhs, hrhs]
  apply (div_le_div_iff₀ (sq_pos_of_pos hd) hn).mpr
  nlinarith

include hsym hidem hn hdegree

/-- The independent-error residual estimator has conditional risk
`C/n + 4 b^4` when half the sample remains as residual degrees of freedom.
Its approximation and uniform-size hypotheses are about the actual
regression vector, not about estimator risk or variance. -/
theorem independent_projection_half_degrees_mse (H b : ℝ) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hf : ∀ i, |f i| ≤ H) (he : projectionEnergy (A *ᵥ f) ≤ Fintype.card ι * b ^ 2)
    (hε : ∀ i, MemLp (ε i) 4 μ) (hind : iIndepFun ε μ)
    (hmean : ∀ i, (∫ ω, ε i ω ∂μ) = 0)
    (hsecond : ∀ i, (∫ ω, ε i ω ^ 2 ∂μ) = V)
    (hfourth : ∀ i, (∫ ω, ε i ω ^ 4 ∂μ) ≤ C₄) :
    (∫ ω, (projectionEstimator A (f + fun i => ε i ω) - V) ^ 2 ∂μ) ≤
      (4 * max C₄ (2 * V ^ 2) + 32 * V * H ^ 2) / Fintype.card ι + 4 * b ^ 4 := by
  have hnreal : (0 : ℝ) < Fintype.card ι := by positivity
  have hd := (half_pos hnreal).trans_le hdegree
  have independent_projection_estimator_mse_bound :
      (∫ ω, (projectionEstimator A (f + fun i => ε i ω) - V) ^ 2 ∂μ) ≤
        (2 * max C₄ (2 * V ^ 2) * A.trace + 8 * V * projectionEnergy (A *ᵥ f)) / A.trace ^ 2 +
          (projectionEnergy (A *ᵥ f) / A.trace) ^ 2 := by
    have htwo (i : ι) : MemLp (ε i) 2 μ := (hε i).mono_exponent (by norm_num)
    apply projection_estimator_mse_bound hsym hidem hd
      htwo hmean (projection_coordinate_covariance htwo hind hmean hsecond)
      (independent_error_product_memLp_two hε)
      (independent_error_product_covariance hind hε hmean hsecond)
    · intro i
      have hf := hfourth i
      have hmax := le_max_left C₄ (2 * V ^ 2)
      nlinarith [sq_nonneg V]
    order
  apply independent_projection_estimator_mse_bound.trans
  exact projection_half_degrees_risk_algebra hnreal hd hdegree
    (projectionEnergy_nonneg _) (by
        apply (projection_energy_le hsym hidem).trans
        unfold projectionEnergy dotProduct
        trans ∑ _i : ι, H ^ 2
        · apply Finset.sum_le_sum
          intro i hi
          have hs := (sq_le_sq₀ (abs_nonneg _) hH).mpr (hf i)
          rw [sq_abs] at hs
          linarith
        simp) he hV
    ((by positivity : (0 : ℝ) ≤ 2 * V ^ 2).trans (le_max_right C₄ (2 * V ^ 2)))

end

variable {d : ℕ} (C : ModelConstants d)

/-- A uniform stochastic constant depending only on the fixed model. -/
def gridProjectionConstant : ℝ :=
  4 * max C.fourthBound (2 * C.varianceUpper ^ 2) +
    32 * C.varianceUpper * C.holderBound ^ 2

theorem gridProjectionConstant_nonneg :
    0 ≤ gridProjectionConstant C := by
  have hV := C.varianceLower_pos.trans C.variance_interval
  unfold gridProjectionConstant
  positivity

end NearlyMinimax
