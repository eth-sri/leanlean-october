module

public import Mathlib

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section
namespace NearlyMinimax

set_option backward.isDefEq.respectTransparency false

def projectionEnergy {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := x ⬝ᵥ x
def projectionQuadratic {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ x)
def projectionEstimator {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  projectionQuadratic A x / A.trace

theorem projectionEnergy_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ projectionEnergy x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma projection_quadratic_eq_energy {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hsym : Aᵀ = A) (hidem : A * A = A) (f : ι → ℝ) :
    projectionQuadratic A f = projectionEnergy (A *ᵥ f) := by
  unfold projectionQuadratic projectionEnergy; symm
  rw [dotProduct_mulVec, ← mulVec_transpose, hsym, mulVec_mulVec, hidem, dotProduct_comm]

theorem projection_energy_le {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hsym : Aᵀ = A) (hidem : A * A = A) (f : ι → ℝ) :
    projectionEnergy (A *ᵥ f) ≤ projectionEnergy f := by
  have horth : (A *ᵥ f) ⬝ᵥ (f - A *ᵥ f) = 0 := by
    rw [dotProduct_sub, dotProduct_comm (A *ᵥ f) f]
    have := projection_quadratic_eq_energy A hsym hidem f
    unfold projectionQuadratic projectionEnergy at this; rw [this, sub_self]
  have hdecomp : projectionEnergy f = projectionEnergy (A *ᵥ f) + projectionEnergy (f - A *ᵥ f) := by
    conv_lhs => rw [show f = A *ᵥ f + (f - A *ᵥ f) by abel]
    unfold projectionEnergy
    rw [dotProduct_add, add_dotProduct, add_dotProduct, horth, dotProduct_comm (f - A *ᵥ f) (A *ᵥ f), horth]; ring
  linarith [projectionEnergy_nonneg (f - A *ᵥ f)]

theorem projection_approximation_bound {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hsym : Aᵀ = A) (hidem : A * A = A)
    (f q : ι → ℝ) (hq : A *ᵥ q = 0) (b : ℝ) (hb : 0 ≤ b) (happrox : ∀ i, |f i - q i| ≤ b) :
    projectionEnergy (A *ᵥ f) ≤ Fintype.card ι * b ^ 2 := by
  rw [show A *ᵥ f = A *ᵥ (f - q) by rw [mulVec_sub, hq, sub_zero]]
  refine (projection_energy_le A hsym hidem (f - q)).trans ?_
  unfold projectionEnergy dotProduct
  exact (Finset.sum_le_sum (g := fun _ => b ^ 2) fun i _ => by
    have hs := (sq_le_sq₀ (abs_nonneg _) hb).mpr (happrox i)
    rw [sq_abs] at hs; simpa only [Pi.sub_apply, pow_two] using hs).trans_eq (by simp)

private lemma projection_quadratic_add {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hsym : Aᵀ = A) (f ε : ι → ℝ) :
    projectionQuadratic A (f + ε) = projectionQuadratic A f + 2 * ((A *ᵥ f) ⬝ᵥ ε) + projectionQuadratic A ε := by
  unfold projectionQuadratic
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    show f ⬝ᵥ (A *ᵥ ε) = (A *ᵥ f) ⬝ᵥ ε by rw [dotProduct_mulVec, ← mulVec_transpose, hsym],
    dotProduct_comm ε (A *ᵥ f)]; ring

private lemma projection_quadratic_sum {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    projectionQuadratic A x = ∑ i, ∑ j, A i j * x i * x j := by
  unfold projectionQuadratic mulVec dotProduct; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem projection_coordinate_covariance {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : Ω → ι → ℝ) (V : ℝ) (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hind : iIndepFun (fun i ω => ε ω i) μ)
    (hmean : ∀ i, (∫ ω, ε ω i ∂μ) = 0) (hsecond : ∀ i, (∫ ω, (ε ω i) ^ 2 ∂μ) = V) :
    ∀ i j, (∫ ω, ε ω i * ε ω j ∂μ) = if i = j then V else 0 := fun i j => by
  by_cases hij : i = j
  · subst j; simp only [↓reduceIte, ← pow_two]; exact hsecond i
  · simp only [hij, ↓reduceIte]
    simpa only [Pi.mul_apply, hmean, mul_zero] using
      (hind.indepFun hij).integral_mul_eq_mul_integral (hε i).aestronglyMeasurable (hε j).aestronglyMeasurable

theorem projection_degrees_of_freedom_bound {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (hidem : P * P = P)
    (hrange : LinearMap.range P.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    (Fintype.card ι : ℝ) - Fintype.card κ ≤ (1 - P).trace := by
  have hi : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin ∘ₗ P.mulVecLin = P.mulVecLin; rw [← mulVecLin_mul, hidem]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem P.mulVecLin).mpr hi).trace
  change LinearMap.trace ℝ (ι → ℝ) P.mulVecLin = (P.rank : ℝ) at ht
  rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq] at ht
  have hr : (P.rank : ℝ) ≤ Fintype.card κ := by exact_mod_cast (Submodule.finrank_mono hrange).trans B.rank_le_card_width
  rw [trace_sub, trace_one, ht]; linarith

theorem projection_complement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hsym : Pᵀ = P) (hidem : P * P = P) :
    (1 - P)ᵀ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P :=
  ⟨by rw [transpose_sub, transpose_one, hsym],
   by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hidem]; abel⟩

theorem projection_estimator_memLp_two {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Matrix ι ι ℝ) (hsym : Aᵀ = A) (f : ι → ℝ) (ε : Ω → ι → ℝ)
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hproducts : ∀ i j, MemLp (fun ω => ε ω i * ε ω j) 2 μ) :
    MemLp (fun ω => projectionEstimator A (f + ε ω)) 2 μ := by
  have hlin : MemLp (fun ω => (A *ᵥ f) ⬝ᵥ ε ω) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ => (hε i).const_mul ((A *ᵥ f) i)
  have hquad : MemLp (fun ω => projectionQuadratic A (ε ω)) 2 μ := by
    simp_rw [projection_quadratic_sum]
    exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => by simpa only [mul_assoc] using (hproducts i j).const_mul (A i j)
  have hsum : MemLp (fun ω => projectionQuadratic A f + 2 * ((A *ᵥ f) ⬝ᵥ ε ω) + projectionQuadratic A (ε ω)) 2 μ :=
    ((memLp_const (projectionQuadratic A f)).add (hlin.const_mul 2)).add hquad
  simpa only [projectionEstimator, projection_quadratic_add A hsym f, div_eq_mul_inv, mul_comm] using
    hsum.const_mul A.trace⁻¹

theorem projection_estimator_mse_bound
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Matrix ι ι ℝ)
    (hsym : Aᵀ = A) (hidem : A * A = A) (hd : 0 < A.trace)
    (f : ι → ℝ) (ε : Ω → ι → ℝ) (V C : ℝ) (c : ι → ℝ)
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hmean : ∀ i, (∫ ω, ε ω i ∂μ) = 0)
    (hsecond : ∀ i j, (∫ ω, ε ω i * ε ω j ∂μ) = if i = j then V else 0)
    (hproducts : ∀ i j, MemLp (fun ω => ε ω i * ε ω j) 2 μ)
    (hcov : ∀ i j k l,
      covariance (fun ω => ε ω i * ε ω j) (fun ω => ε ω k * ε ω l) μ =
        (if i = k ∧ j = l then (if i = j then c i else V ^ 2) else 0) +
        (if i = l ∧ j = k ∧ i ≠ j then V ^ 2 else 0))
    (hc : ∀ i, c i ≤ C) (hV : 2 * V ^ 2 ≤ C) :
    (∫ ω, (projectionEstimator A (f + ε ω) - V) ^ 2 ∂μ) ≤
      (2 * C * A.trace + 8 * V * projectionEnergy (A *ᵥ f)) / A.trace ^ 2 +
        (projectionEnergy (A *ᵥ f) / A.trace) ^ 2 := by
  have hX := projection_estimator_memLp_two μ A hsym f ε hε hproducts
  have hlin : MemLp (fun ω => (A *ᵥ f) ⬝ᵥ ε ω) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ => (hε i).const_mul ((A *ᵥ f) i)
  have hquad : MemLp (fun ω => projectionQuadratic A (ε ω)) 2 μ := by
    simp_rw [projection_quadratic_sum]
    exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => by simpa only [mul_assoc] using (hproducts i j).const_mul (A i j)
  have hnoise (M : Matrix ι ι ℝ) : (∫ ω, projectionQuadratic M (ε ω) ∂μ) = V * M.trace := by
    have hij (i j : ι) : Integrable (fun ω => M i j * ε ω i * ε ω j) μ :=
      (((hε i).integrable_mul (hε j)).const_mul (M i j)).congr (Filter.Eventually.of_forall fun _ => by simp [mul_assoc])
    simp_rw [projection_quadratic_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
    simp_rw [integral_finsetSum _ fun j _ => hij _ j, mul_assoc, integral_const_mul, hsecond, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, trace, diag, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hlin0 : (∫ ω, (A *ᵥ f) ⬝ᵥ ε ω ∂μ) = 0 := by
    unfold dotProduct
    rw [integral_finsetSum _ fun i _ => ((hε i).integrable one_le_two).const_mul _]
    simp [integral_const_mul, hmean]
  have hexp : (∫ ω, projectionEstimator A (f + ε ω) ∂μ) = V + projectionEnergy (A *ᵥ f) / A.trace := by
    have hsum : Integrable (fun ω => projectionQuadratic A f + 2 * ((A *ᵥ f) ⬝ᵥ ε ω)) μ :=
      (integrable_const _).add ((hlin.integrable one_le_two).const_mul 2)
    simp_rw [projectionEstimator, projection_quadratic_add A hsym f]
    rw [integral_div, integral_add hsum (hquad.integrable one_le_two),
      integral_add (integrable_const _) ((hlin.integrable one_le_two).const_mul 2), integral_const, probReal_univ, one_smul,
      integral_const_mul, hlin0, mul_zero, add_zero, hnoise A, projection_quadratic_eq_energy A hsym hidem f]
    field_simp [hd.ne']; ring
  have hmse : (∫ ω, (projectionEstimator A (f + ε ω) - V) ^ 2 ∂μ) =
      variance (fun ω => projectionEstimator A (f + ε ω)) μ + (projectionEnergy (A *ᵥ f) / A.trace) ^ 2 := by
    have hvar := variance_eq_sub (hX.sub (memLp_const V))
    change variance (fun ω => projectionEstimator A (f + ε ω) - V) μ =
      (∫ ω, (projectionEstimator A (f + ε ω) - V) ^ 2 ∂μ) - (∫ ω, projectionEstimator A (f + ε ω) - V ∂μ) ^ 2 at hvar
    rw [variance_sub_const hX.aestronglyMeasurable V, integral_sub (hX.integrable one_le_two) (integrable_const V),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hexp, add_sub_cancel_left] at hvar
    linarith
  rw [hmse]
  refine add_le_add ?_ le_rfl
  have hlinvar : variance (fun ω => (A *ᵥ f) ⬝ᵥ ε ω) μ = V * projectionEnergy (A *ᵥ f) := by
    rw [variance_of_integral_eq_zero hlin.aemeasurable hlin0]
    have hid (v : ι → ℝ) : projectionQuadratic (vecMulVec (A *ᵥ f) (A *ᵥ f)) v = ((A *ᵥ f) ⬝ᵥ v) ^ 2 := by
      unfold projectionQuadratic
      rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_comm v (A *ᵥ f)]; simp [pow_two]
    have he := hnoise (vecMulVec (A *ᵥ f) (A *ᵥ f)); simp_rw [hid] at he
    simpa only [trace_vecMulVec, projectionEnergy] using he
  have htr : (∑ i, ∑ j, A i j ^ 2) = A.trace := by
    conv_rhs => rw [← hidem]
    unfold trace diag
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply]; exact Finset.sum_congr rfl fun j _ => by
      rw [show A j i = A i j from congrArg (fun M : Matrix ι ι ℝ => M i j) hsym, pow_two]
  have hqvar : variance (fun ω => projectionQuadratic A (ε ω)) μ ≤ C * A.trace := by
    have hex : (fun ω => projectionQuadratic A (ε ω)) = fun ω => ∑ p : ι × ι, A p.1 p.2 * (ε ω p.1 * ε ω p.2) :=
      funext fun ω => by rw [Fintype.sum_prod_type, projection_quadratic_sum]; simp only [mul_assoc]
    rw [hex, variance_fun_sum fun p : ι × ι => (hproducts p.1 p.2).const_mul (A p.1 p.2), ← htr, Finset.mul_sum]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hs : A j i = A i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hsym
    simp only [ite_and, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hs]
    by_cases hij : i = j <;> simp [hij, Finset.sum_ite_irrel, Finset.sum_ite_eq, pow_two] <;>
      nlinarith [hc j, hV, mul_self_nonneg (A j j), mul_self_nonneg (A i j)]
  have hadd : variance (fun ω => 2 * ((A *ᵥ f) ⬝ᵥ ε ω) + projectionQuadratic A (ε ω)) μ ≤
      2 * C * A.trace + 8 * V * projectionEnergy (A *ᵥ f) := by
    have hn := variance_nonneg (fun ω => 2 * ((A *ᵥ f) ⬝ᵥ ε ω) - projectionQuadratic A (ε ω)) μ
    rw [variance_fun_sub (hlin.const_mul 2) hquad] at hn
    rw [variance_fun_add (hlin.const_mul 2) hquad]
    have h2 : variance (fun ω => 2 * ((A *ᵥ f) ⬝ᵥ ε ω)) μ = 4 * (V * projectionEnergy (A *ᵥ f)) := by
      rw [variance_const_mul, hlinvar]; norm_num
    linarith
  have hvar : variance (fun ω => projectionEstimator A (f + ε ω)) μ =
      A.trace⁻¹ ^ 2 * variance (fun ω => 2 * ((A *ᵥ f) ⬝ᵥ ε ω) + projectionQuadratic A (ε ω)) μ := by
    have hsum : MemLp (fun ω => 2 * ((A *ᵥ f) ⬝ᵥ ε ω) + projectionQuadratic A (ε ω)) 2 μ := (hlin.const_mul 2).add hquad
    simp_rw [projectionEstimator, projection_quadratic_add A hsym f, add_assoc, div_eq_mul_inv, mul_comm _ A.trace⁻¹]
    rw [variance_const_mul, variance_const_add hsum.aestronglyMeasurable]
  rw [hvar]
  exact (mul_le_mul_of_nonneg_left hadd (sq_nonneg _)).trans_eq (by rw [inv_pow, div_eq_mul_inv]; ring)

end NearlyMinimax
