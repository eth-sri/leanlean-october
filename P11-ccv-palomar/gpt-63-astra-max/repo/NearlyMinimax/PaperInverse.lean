module

public import NearlyMinimax.MomentRules
public import RoughRegime.CombinedAnalytic

@[expose] public section

noncomputable section
open RoughRegime.CombinedPolynomial
open scoped Matrix.Norms.L2Operator

namespace NearlyMinimax

section
/-!
# Reciprocal polynomial ingredients for `upper_B.tex`

The imported algebraic and analytic reciprocal construction is specialized to
one parent determinant, exactly the product in the manuscript. Results stated
with Hermitian matrices below explicitly retain that hypothesis. The scalar
exponent bridge identifies the rate parameter with the manuscript's `τ`.
-/

open Polynomial

open RoughRegime.Upper RoughRegime.MatrixUpper

section
variable {a b : ℝ} (ha : 0 < a) (hab : a < b)
include ha hab

/-- Integer powers of the convergence ratio have the manuscript's exponential form. -/
theorem inverse_ratio_pow {m : ℕ} :
    intervalRho a b ^ m = Real.exp (-(m : ℝ) * exteriorTau ((a + b) / (b - a))) := by
  rw [(show intervalRho a b = Real.exp (-exteriorTau ((a + b) / (b - a))) from (exp_neg_exteriorTau ha hab).symm), ← Real.exp_nat_mul]
  ring

end

open RoughRegime.CombinedAnalytic

/-- The entry-variable type for the current matrix and its single parent. -/
abbrev parentInverseVariables (r : ℕ) := Variables r (fun _ : Fin 1 => r)

/-- Exact free-entry polynomial implementing the manuscript's single-parent truncation. -/
def parentInverseEntryPolynomial (a b : ℝ) {r : ℕ} (m : ℕ) (i j : Fin r) :
    MvPolynomial (parentInverseVariables r) ℝ :=
  truncationEntryPolynomial (fun _ : Fin 1 => r) a b i j m

section
variable {r : ℕ} (a b : ℝ) (A C : Matrix (Fin r) (Fin r) ℝ) (m : ℕ)

/-- Evaluating the free-entry polynomials gives `P_m(A,C)`. -/
def parentInversePolynomial : Matrix (Fin r) (Fin r) ℝ :=
  truncationMatrix a b A (fun _ : Fin 1 => C) m

/-- The concrete matrix is evaluation of its entry polynomials for arbitrary matrices. -/
theorem parentInversePolynomial_eval
    (i j : Fin r) :
    parentInversePolynomial a b A C m i j =
      MvPolynomial.eval (entryValuation A (fun _ : Fin 1 => C))
        (parentInverseEntryPolynomial a b m i j) := rfl

/-- A finite positive constant independent of matrix entries and truncation degree. -/
def parentInverseErrorConstant (r : ℕ) : ℝ :=
  2 ^ (r + 1) * (intervalGeometricMean a b ^ (r + 1))⁻¹ *
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ r * intervalRho a b ^ k

theorem parentInverseErrorConstant_pos (ha : 0 < a) (hab : a < b) (r : ℕ) :
    0 < parentInverseErrorConstant a b r := by
  have hr := intervalRho_pos ha hab
  have hg :=
    Real.sqrt_pos.mpr (mul_pos ha (ha.trans hab))
  have hs := RoughRegime.SeriesBounds.weighted_geometric_summable r hr
    (intervalRho_lt_one ha hab)
  have ht : 0 < ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ r * intervalRho a b ^ k := by
    apply hs.tsum_pos (fun k => by positivity) 0
    simp
  unfold parentInverseErrorConstant
  positivity

end

/-- Scalar-matrix conjugation as an algebra homomorphism. -/
def matrixSimilarity {n : Type*} [Fintype n] [DecidableEq n]
    (Q : (Matrix n n ℝ)ˣ) : Matrix n n ℝ →ₐ[ℝ] Matrix n n ℝ where
  toFun A := (Q : Matrix n n ℝ) * A * (↑Q⁻¹ : Matrix n n ℝ)
  map_one' := by simp
  map_mul' A B := by simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp

section
variable {n : Type*} [Fintype n] [DecidableEq n] (Q : (Matrix n n ℝ)ˣ) {A : Matrix n n ℝ}

/-- Every matrix polynomial commutes with similarity. -/
theorem aeval_matrixSimilarity
    {P : ℝ[X]} :
    Polynomial.aeval (matrixSimilarity Q A) P = matrixSimilarity Q (Polynomial.aeval A P) := Polynomial.aeval_algHom_apply (matrixSimilarity Q) A P

/-- The operator norm under similarity gains only its condition-number factor. -/
theorem matrixSimilarity_norm_le :
    ‖matrixSimilarity Q A‖ ≤ ‖(Q : Matrix n n ℝ)‖ * ‖(↑Q⁻¹ : Matrix n n ℝ)‖ * ‖A‖ := by
  apply le_trans (norm_mul_le _ _)
  apply LE.le.trans_eq (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  ring

/-- Matrix inversion commutes with similarity, including singular matrices. -/
theorem matrixSimilarity_inv :
    (matrixSimilarity Q A)⁻¹ = matrixSimilarity Q A⁻¹ := by
  change ((Q : Matrix n n ℝ) * A * (↑Q⁻¹ : Matrix n n ℝ))⁻¹ =
    (Q : Matrix n n ℝ) * A⁻¹ * (↑Q⁻¹ : Matrix n n ℝ)
  simp only [Matrix.mul_inv_rev, ← Matrix.coe_units_inv, inv_inv, Matrix.mul_assoc]

end

open RoughRegime.MatrixDeterminant

section
variable {n : Type*} [Fintype n] [DecidableEq n] (a b : ℝ) (Q : (Matrix n n ℝ)ˣ)
  (A : Matrix n n ℝ)

private theorem kernelSeries_coefficient
    (k : ℕ) :
    coefficientMatrix k (kernelSeries a b A) =
      Polynomial.aeval A (kernelCoefficientPolynomial a b k) := by
  ext i j
  simp only [coefficientMatrix, kernelSeries, PowerSeries.coeff_mk]

/-- The reciprocal kernel formal series commutes with arbitrary invertible similarity. -/
theorem kernelSeries_matrixSimilarity :
    kernelSeries a b (matrixSimilarity Q A) =
      PowerSeries.C.mapMatrix (Q : Matrix n n ℝ) * kernelSeries a b A *
        PowerSeries.C.mapMatrix (↑Q⁻¹ : Matrix n n ℝ) := by
  ext i j k
  change (coefficientMatrix k (kernelSeries a b (matrixSimilarity Q A))) i j =
    (coefficientMatrix k (_ * _ * _)) i j
  rw [coefficientMatrix_mul_constant, coefficientMatrix_constant_mul,
      kernelSeries_coefficient, kernelSeries_coefficient]
  exact congrArg (fun M : Matrix n n ℝ => M i j)
    (aeval_matrixSimilarity Q)

/-- The parent reciprocal determinant formal series is similarity invariant. -/
theorem kernelSeries_det_matrixSimilarity :
    (kernelSeries a b (matrixSimilarity Q A)).det = (kernelSeries a b A).det := by
  rw [kernelSeries_matrixSimilarity]
  simpa using Matrix.det_units_conj
      (Units.map (PowerSeries.C.mapMatrix : Matrix n n ℝ →+* Matrix n n (PowerSeries ℝ)).toMonoidHom Q)
      (kernelSeries a b A)

end

section
variable {r : ℕ} (a b : ℝ) (Q R : (Matrix (Fin r) (Fin r) ℝ)ˣ)
  (A C : Matrix (Fin r) (Fin r) ℝ)

private theorem matrixSeries_kernel_matrixSimilarity :
    matrixSeries (kernelSeries a b (matrixSimilarity Q A)) =
      PowerSeries.map (matrixSimilarity Q).toRingHom (matrixSeries (kernelSeries a b A)) := by
  apply PowerSeries.ext
  intro k
  rw [matrixSeries_coefficient, PowerSeries.coeff_map, matrixSeries_coefficient,
    kernelSeries_coefficient, kernelSeries_coefficient]
  exact aeval_matrixSimilarity Q

private theorem matrixSimilarity_scalar {n : Type*} [Fintype n] [DecidableEq n]
    (Q : (Matrix n n ℝ)ˣ) {x : ℝ} :
    matrixSimilarity Q (Matrix.scalar n x) = Matrix.scalar n x := (matrixSimilarity Q).commutes x

private theorem combinedSeries_parent_matrixSimilarity :
    combinedSeries a b (matrixSimilarity Q A) (fun _ : Fin 1 => matrixSimilarity R C) =
      PowerSeries.map (matrixSimilarity Q).toRingHom (combinedSeries a b A (fun _ : Fin 1 => C)) := by
  rw [combinedSeries, combinedSeries, map_mul, matrixSeries_kernel_matrixSimilarity]
  simp only [Fin.prod_univ_one, kernelSeries_det_matrixSimilarity]
  congr 1
  apply PowerSeries.ext
  intro k
  simp only [PowerSeries.coeff_map]
  change Matrix.scalar (Fin r) _ = matrixSimilarity Q (Matrix.scalar (Fin r) _)
  exact (matrixSimilarity_scalar Q).symm

end

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n ℝ) {r : ℕ} [NeZero r]
  {a b : ℝ} (ha : 0 < a) (hab : a < b) {A C T : Matrix (Fin r) (Fin r) ℝ}
  (hA : A.IsHermitian) (hC : C.IsHermitian) (hSpecA : spectrum ℝ A ⊆ Set.Icc a b)
  (hSpecC : spectrum ℝ C ⊆ Set.Icc a b) (Q R : (Matrix (Fin r) (Fin r) ℝ)ˣ) {χ : ℝ}
  (hχ : ‖(Q : Matrix (Fin r) (Fin r) ℝ)‖ * ‖(↑Q⁻¹ : Matrix (Fin r) (Fin r) ℝ)‖ ≤ χ)
  (β βminus : Fin r → ℝ) {m : ℕ}
include ha hab hA hC hSpecA hSpecC hχ in
/-- (U4-approx) for arbitrary matrices similar to symmetric spectral matrices, with condition gain `χ`. -/
theorem parent_inverse_similar_error :
    ‖(matrixSimilarity R C).det⁻¹ • (matrixSimilarity Q A)⁻¹ -
      parentInversePolynomial a b (matrixSimilarity Q A) (matrixSimilarity R C) m‖ ≤
        χ * parentInverseErrorConstant a b r * ((m + 1 : ℕ) : ℝ) ^ r *
          Real.exp (-(m : ℝ) * exteriorTau ((a + b) / (b - a))) := by
  have hdet : (matrixSimilarity R C).det = C.det := Matrix.det_units_conj R C
  have parentInversePolynomial_matrixSimilarity :
      parentInversePolynomial a b (matrixSimilarity Q A) (matrixSimilarity R C) m =
        matrixSimilarity Q (parentInversePolynomial a b A C m) := by
    rw [parentInversePolynomial, parentInversePolynomial,
      truncationMatrix_eq_scaled_sum, truncationMatrix_eq_scaled_sum]
    simp_rw [combinedSeries_parent_matrixSimilarity, PowerSeries.coeff_map]
    simp
  rw [hdet, matrixSimilarity_inv, parentInversePolynomial_matrixSimilarity, ← map_smul, ← map_sub]
  apply (matrixSimilarity_norm_le Q).trans
  apply (mul_le_mul_of_nonneg_right hχ (norm_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left (show ‖C.det⁻¹ • A⁻¹ - parentInversePolynomial a b A C m‖ ≤
      parentInverseErrorConstant a b r * ((m + 1 : ℕ) : ℝ) ^ r *
        Real.exp (-(m : ℝ) * exteriorTau ((a + b) / (b - a))) by
      have h := matrix_determinant_truncation_error (N := 1) (dims := fun _ : Fin 1 => r) ha hab hA hSpecA (fun _ => hC) (fun _ => hSpecC) m
      simp only [Fin.sum_univ_one, Fin.prod_univ_one] at h
      apply h.trans_eq
      rw [inverse_ratio_pow ha hab]
      unfold parentInverseErrorConstant
      ring) ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hχ)).trans_eq
  ring

/-- The determinant-cleared fitted increment numerator from (Udef-increment). -/
def incrementNumerator (C T : Matrix n n ℝ) (β βminus : n → ℝ) : n → ℝ :=
  C.det • β - G.mulVec (T.mulVec (C.adjugate.mulVec βminus))

/-- The adjugate identity proves (U5-identity) for every invertible current and parent matrix. -/
theorem incrementNumerator_identity (C T : Matrix n n ℝ) (hG : G.det ≠ 0) (hC : C.det ≠ 0) (β βminus : n → ℝ) :
    C.det⁻¹ • G⁻¹.mulVec (incrementNumerator G C T β βminus) =
      G⁻¹.mulVec β - T.mulVec (C⁻¹.mulVec βminus) := by
  rw [incrementNumerator, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG), Matrix.one_mulVec,
    smul_sub, smul_smul, inv_mul_cancel₀ hC, one_smul]
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, Matrix.mulVec_smul]

include ha

/-- Positive-interval spectrum proves nonzero determinant, without an invertibility hypothesis. -/
theorem spectral_det_ne_zero
    {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hSpec : spectrum ℝ A ⊆ Set.Icc a b) : A.det ≠ 0 := by
  rw [hA.det_eq_prod_eigenvalues]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact ne_of_gt (ha.trans_le (hSpec (hA.eigenvalues_mem_spectrum_real i)).1)

include hab

include hA hC hSpecA hSpecC hχ

/-- Determinant clearing preserves the small increment with the precise spectral-size factor. -/
theorem increment_numerator_norm_le :
    let G := matrixSimilarity Q A
    let Cminus := matrixSimilarity R C
    ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (incrementNumerator G Cminus T β βminus)‖ ≤
      χ * b ^ (r + 1) * ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
        (G⁻¹.mulVec β - T.mulVec (Cminus⁻¹.mulVec βminus))‖ := by
  dsimp only
  let G := matrixSimilarity Q A
  let Cminus := matrixSimilarity R C
  let δ := G⁻¹.mulVec β - T.mulVec (Cminus⁻¹.mulVec βminus)
  have hG : G.det ≠ 0 := by
    rw [show G.det = A.det from Matrix.det_units_conj Q A]
    exact spectral_det_ne_zero ha hA hSpecA
  have hCm : Cminus.det ≠ 0 := by
    rw [show Cminus.det = C.det from Matrix.det_units_conj R C]
    exact spectral_det_ne_zero ha hC hSpecC
  have hb := ha.trans hab
  have hnG : ‖G‖ ≤ χ * b := by
    apply (matrixSimilarity_norm_le Q).trans
    apply (mul_le_mul_of_nonneg_right hχ (norm_nonneg A)).trans
    exact mul_le_mul_of_nonneg_left (by
        rw [← cfc_id ℝ A (Matrix.isHermitian_iff_isSelfAdjoint.mp hA)]
        apply norm_cfc_le (by linarith)
        intro x hx
        have h := hSpecA hx
        simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (ha.le.trans h.1)] using h.2)
          ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hχ)
  have hdC : |Cminus.det| ≤ b ^ r := by
    rw [show Cminus.det = C.det from Matrix.det_units_conj R C]
    have spectral_det_abs_le : |C.det| ≤ b ^ Fintype.card (Fin r) := by
      rw [hC.det_eq_prod_eigenvalues, Finset.abs_prod]
      calc
        ∏ i, |hC.eigenvalues i| ≤ ∏ _i : (Fin r), b := by
          apply Finset.prod_le_prod₀
          · simp
          · intro i hi
            have h := hSpecC (hC.eigenvalues_mem_spectrum_real i)
            grind
        _ = _ := by simp
    simpa using spectral_det_abs_le
  change ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (incrementNumerator G Cminus T β βminus)‖ ≤ _
  have incrementNumerator_factorization :
      incrementNumerator G Cminus T β βminus =
        Cminus.det • G.mulVec (G⁻¹.mulVec β - T.mulVec (Cminus⁻¹.mulVec βminus)) := by
    have hid := incrementNumerator_identity G Cminus T hG hCm β βminus
    simpa only [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hCm, one_smul,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG), Matrix.one_mulVec] using congrArg (fun v : (Fin r) → ℝ => Cminus.det • G.mulVec v) hid
  rw [incrementNumerator_factorization]
  change ‖Cminus.det • (EuclideanSpace.equiv (Fin r) ℝ).symm (G.mulVec δ)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  have hv := G.l2_opNorm_mulVec ((EuclideanSpace.equiv (Fin r) ℝ).symm δ)
  apply le_trans (mul_le_mul hdC hv (norm_nonneg _) (by positivity))
  apply LE.le.trans_eq (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnG (norm_nonneg _))
    (by positivity))
  ring

end

section
/-! Free-coordinate increment polynomials and their vector-moment structure in Lemma U5(3). -/

open MvPolynomial

section
variable (r : ℕ)

/-- Current and parent matrix entries together with their regression and density vector moments. -/
abbrev incrementVariables := parentInverseVariables r ⊕ (Bool × Bool × Fin r)

def currentVariableMatrix : Matrix (Fin r) (Fin r) (MvPolynomial (parentInverseVariables r) ℝ) :=
  fun i j => X (Sum.inl (i, j))

def parentVariableMatrix : Matrix (Fin r) (Fin r) (MvPolynomial (parentInverseVariables r) ℝ) :=
  fun i j => X (Sum.inr ⟨0, (i, j)⟩)

end

section
variable {V : Type*} {r : ℕ} (a b : ℝ) (T : Matrix (Fin r) (Fin r) ℝ) (y : ℝ) (m : ℕ)
  (parent response : Bool) (i : Fin r)

def vectorMoment :
    MvPolynomial (incrementVariables r) ℝ := X (Sum.inr (parent, response, i))

def rawNumeratorPolynomial : MvPolynomial (incrementVariables r) ℝ :=
  rename Sum.inl (parentVariableMatrix r).det * vectorMoment false response i -
    ∑ j, ∑ k, ∑ l,
      rename Sum.inl (currentVariableMatrix r i j) * C (T j k) *
      rename Sum.inl ((parentVariableMatrix r).adjugate k l) * vectorMoment true response l

/-- The exact determinant-cleared numerator, affine in the formal response `y`. -/
def numeratorPolynomial :
    MvPolynomial (incrementVariables r) ℝ :=
  rawNumeratorPolynomial T false i - C y * rawNumeratorPolynomial T true i

def incrementEntryPolynomial : MvPolynomial (incrementVariables r) ℝ :=
  ∑ j, rename Sum.inl (parentInverseEntryPolynomial a b m i j) * numeratorPolynomial T y j

private theorem determinant_degree_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial V ℝ)) (hM : ∀ i j, (M i j).totalDegree ≤ 1) :
    M.det.totalDegree ≤ Fintype.card n := by
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ hσ
  simp only [Units.smul_def]
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  apply (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
  apply LE.le.trans_eq (Finset.sum_le_sum (fun i hi => hM _ _))
  simp

private theorem adjugate_degree_le
    (M : Matrix (Fin r) (Fin r) (MvPolynomial V ℝ))
    (hM : ∀ i j, (M i j).totalDegree ≤ 1) (i j : Fin r) :
    (M.adjugate i j).totalDegree ≤ r - 1 := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have hz : ((-1 : MvPolynomial V ℝ) ^ (j.val + i.val)).totalDegree ≤ 0 := by
      simpa using MvPolynomial.totalDegree_pow (-1 : MvPolynomial V ℝ) (j.val + i.val)
    simpa using Nat.add_le_add hz
      (determinant_degree_le (M.submatrix j.succAbove i.succAbove) (fun i j => hM _ _))

end

section
variable {r : ℕ} [NeZero r] {a b : ℝ} {T : Matrix (Fin r) (Fin r) ℝ} {y : ℝ} {m : ℕ}
  {response : Bool} {i : Fin r}

/-- The cleared numerator has total degree at most `r+1`. -/
theorem rawNumeratorPolynomial_degree :
    (rawNumeratorPolynomial T response i).totalDegree ≤ r + 1 := by
  unfold rawNumeratorPolynomial
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    apply Nat.add_le_add
    · apply (MvPolynomial.totalDegree_rename_le _ _).trans
      simpa using determinant_degree_le (parentVariableMatrix r) (by simp [parentVariableMatrix])
    · simp [vectorMoment]
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    apply MvPolynomial.totalDegree_finsetSum_le
    intro k hk
    apply MvPolynomial.totalDegree_finsetSum_le
    intro l hl
    have hadj' := (MvPolynomial.totalDegree_rename_le
      (Sum.inl : parentInverseVariables r → incrementVariables r) _).trans
        (adjugate_degree_le (parentVariableMatrix r) (by simp [parentVariableMatrix]) k l)
    have hA : (rename Sum.inl (currentVariableMatrix r i j) :
        MvPolynomial (incrementVariables r) ℝ).totalDegree ≤ 1 := by simp [currentVariableMatrix]
    have h1 := MvPolynomial.totalDegree_mul
      (rename Sum.inl (currentVariableMatrix r i j) : MvPolynomial (incrementVariables r) ℝ) (C (T j k))
    have h2 := MvPolynomial.totalDegree_mul
      (rename Sum.inl (currentVariableMatrix r i j) * C (T j k) : MvPolynomial (incrementVariables r) ℝ)
      (rename Sum.inl ((parentVariableMatrix r).adjugate k l))
    have h3 := MvPolynomial.totalDegree_mul
      (rename Sum.inl (currentVariableMatrix r i j) * C (T j k) *
        rename Sum.inl ((parentVariableMatrix r).adjugate k l)) (vectorMoment true response l)
    simp only [MvPolynomial.totalDegree_C, add_zero] at h1
    have hv : (vectorMoment true response l).totalDegree = 1 := by simp [vectorMoment]
    rw [hv] at h3
    have hr := NeZero.ne r
    omega

/-- The complete free-moment increment has the paper's degree bound `m+r+1`. -/
theorem incrementEntryPolynomial_degree :
    (incrementEntryPolynomial a b T y m i).totalDegree ≤ m + r + 1 := by
  unfold incrementEntryPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  apply (MvPolynomial.totalDegree_mul _ _).trans
  exact (Nat.add_le_add ((MvPolynomial.totalDegree_rename_le _ _).trans
    (truncationEntryPolynomial_degree a b i j m))
    (by
      unfold numeratorPolynomial
      apply (MvPolynomial.totalDegree_sub _ _).trans
      apply max_le (rawNumeratorPolynomial_degree)
      apply (MvPolynomial.totalDegree_mul _ _).trans
      simpa using rawNumeratorPolynomial_degree)).trans_eq (by omega)

end

section
variable {r : ℕ} (a b : ℝ) (T : Matrix (Fin r) (Fin r) ℝ) (y : ℝ) (response : Bool)
  (m : ℕ) (i : Fin r)

def rawIncrementEntryPolynomial : MvPolynomial (incrementVariables r) ℝ :=
  ∑ j, rename Sum.inl (parentInverseEntryPolynomial a b m i j) *
    rawNumeratorPolynomial T response j

/-- The response variable appears only affinely in the entire increment polynomial. -/
theorem incrementEntryPolynomial_affine :
    incrementEntryPolynomial a b T y m i =
      rawIncrementEntryPolynomial a b T false m i - C y *
        rawIncrementEntryPolynomial a b T true m i := by
  unfold incrementEntryPolynomial numeratorPolynomial rawIncrementEntryPolynomial
  have he (j : Fin r) :
      rename Sum.inl (parentInverseEntryPolynomial a b m i j) *
        (C y * rawNumeratorPolynomial T true j) =
      C y * (rename Sum.inl (parentInverseEntryPolynomial a b m i j) *
        rawNumeratorPolynomial T true j) := mul_left_comm _ _ _
  simp_rw [mul_sub, he]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

end

/-- Evaluation substitutes the current and parent Gram entries and the two vector families. -/
def incrementValuation {r : ℕ} (A C : Matrix (Fin r) (Fin r) ℝ)
    (U V : Bool → Fin r → ℝ) : incrementVariables r → ℝ
  | Sum.inl x => entryValuation A (fun _ : Fin 1 => C) x
  | Sum.inr (parent, response, i) => if parent then V response i else U response i

variable {r : ℕ} (a b : ℝ) (A C T : Matrix (Fin r) (Fin r) ℝ) (U V : Bool → Fin r → ℝ)
  (y : ℝ) (m : ℕ) (response : Bool) (i : Fin r)

private theorem rawNumeratorPolynomial_eval :
    eval (incrementValuation A C U V) (rawNumeratorPolynomial T response i) =
      incrementNumerator A C T (U response) (V response) i := by
  let f := MvPolynomial.eval₂Hom (RingHom.id ℝ) (entryValuation A (fun _ : Fin 1 => C))
  have hm : f.mapMatrix (parentVariableMatrix r) = C := by
    ext j k
    simp [f, parentVariableMatrix, entryValuation, RingHom.mapMatrix_apply]
  have hd : eval (incrementValuation A C U V)
      (rename Sum.inl (parentVariableMatrix r).det) = C.det := by
    rw [MvPolynomial.eval_rename]
    change f (parentVariableMatrix r).det = C.det
    rw [f.map_det, hm]
  have ha (k l : Fin r) : eval (incrementValuation A C U V)
      (rename Sum.inl ((parentVariableMatrix r).adjugate k l)) = C.adjugate k l := by
    rw [MvPolynomial.eval_rename]
    change f ((parentVariableMatrix r).adjugate k l) = C.adjugate k l
    have h := congrArg (fun M => M k l) (f.map_adjugate (parentVariableMatrix r))
    rw [hm] at h
    exact h
  simp only [rawNumeratorPolynomial, eval_sub, eval_mul, eval_sum, eval_C, hd, ha]
  simp only [vectorMoment, eval_X, incrementValuation, Bool.false_eq_true, ↓reduceIte,
    currentVariableMatrix, rename_X, entryValuation]
  simp only [incrementNumerator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- Evaluating the free polynomial gives exactly the paper's cleared numerator for `β-yμ`. -/
theorem numeratorPolynomial_eval :
    eval (incrementValuation A C U V) (numeratorPolynomial T y i) =
      incrementNumerator A C T (U false - y • U true) (V false - y • V true) i := by
  rw [numeratorPolynomial, eval_sub, eval_mul, eval_C,
    rawNumeratorPolynomial_eval, rawNumeratorPolynomial_eval]
  simp only [incrementNumerator, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, smul_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Evaluation recovers the actual fitted-increment polynomial for arbitrary free Gram matrices. -/
theorem incrementEntryPolynomial_eval :
    eval (incrementValuation A C U V) (incrementEntryPolynomial a b T y m i) =
      (parentInversePolynomial a b A C m).mulVec
        (incrementNumerator A C T (U false - y • U true) (V false - y • V true)) i := by
  simp only [incrementEntryPolynomial, eval_sum, eval_mul, numeratorPolynomial_eval]
  simp_rw [MvPolynomial.eval_rename]
  rfl

/-- The exact polynomial propagates any explicitly supplied small-increment bound to U5(2). -/
theorem incrementEntryPolynomial_error [NeZero r]
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (A C T : Matrix (Fin r) (Fin r) ℝ) (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hSpecA : spectrum ℝ A ⊆ Set.Icc a b) (hSpecC : spectrum ℝ C ⊆ Set.Icc a b)
    (Q R : (Matrix (Fin r) (Fin r) ℝ)ˣ) (χ : ℝ)
    (hχ : ‖(Q : Matrix (Fin r) (Fin r) ℝ)‖ * ‖(↑Q⁻¹ : Matrix (Fin r) (Fin r) ℝ)‖ ≤ χ)
    (U V : Bool → Fin r → ℝ) (y ε : ℝ)
    (hδ : ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
      ((matrixSimilarity Q A)⁻¹.mulVec (U false - y • U true) -
        T.mulVec ((matrixSimilarity R C)⁻¹.mulVec (V false - y • V true)))‖ ≤ ε)
    (m : ℕ) :
    let G := matrixSimilarity Q A
    let Cminus := matrixSimilarity R C
    ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
      ((fun i => eval (incrementValuation G Cminus U V)
          (incrementEntryPolynomial a b T y m i)) -
        (G⁻¹.mulVec (U false - y • U true) -
          T.mulVec (Cminus⁻¹.mulVec (V false - y • V true))))‖ ≤
      (χ ^ 2 * b ^ (r + 1) * parentInverseErrorConstant a b r) * ε *
        ((m + 1 : ℕ) : ℝ) ^ r *
        Real.exp (-(m : ℝ) * exteriorTau ((a + b) / (b - a))) := by
  dsimp only
  simp_rw [incrementEntryPolynomial_eval]
  let β := U false - y • U true
  let βminus := V false - y • V true
  have hχ0 := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hχ
  have hb := ha.trans hab
  have hM := parentInverseErrorConstant_pos a b ha hab r
  have hn := increment_numerator_norm_le ha hab (T := T) hA hC hSpecA hSpecC Q R hχ β βminus
  dsimp only at hn
  have he :
      let G := matrixSimilarity Q A
      let Cminus := matrixSimilarity R C
      let N := incrementNumerator G Cminus T β βminus
      ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
        ((parentInversePolynomial a b G Cminus m).mulVec N -
          (G⁻¹.mulVec β - T.mulVec (Cminus⁻¹.mulVec βminus)))‖ ≤
        (χ * parentInverseErrorConstant a b r * ((m + 1 : ℕ) : ℝ) ^ r *
          Real.exp (-(m : ℝ) * exteriorTau ((a + b) / (b - a)))) *
          ‖(EuclideanSpace.equiv (Fin r) ℝ).symm N‖ := by
    dsimp only
    let G := matrixSimilarity Q A
    let Cminus := matrixSimilarity R C
    let N := incrementNumerator G Cminus T β βminus
    have hid := incrementNumerator_identity G Cminus T (by
        rw [show G.det = A.det from Matrix.det_units_conj Q A]
        exact spectral_det_ne_zero ha hA hSpecA) (by
        rw [show Cminus.det = C.det from Matrix.det_units_conj R C]
        exact spectral_det_ne_zero ha hC hSpecC) β βminus
    change ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
      ((parentInversePolynomial a b G Cminus m).mulVec N -
        (G⁻¹.mulVec β - T.mulVec (Cminus⁻¹.mulVec βminus)))‖ ≤ _
    rw [← hid, ← Matrix.smul_mulVec, ← Matrix.sub_mulVec]
    apply
      ((parentInversePolynomial a b G Cminus m - Cminus.det⁻¹ • G⁻¹).l2_opNorm_mulVec
        ((EuclideanSpace.equiv (Fin r) ℝ).symm N)).trans
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right
      (parent_inverse_similar_error ha hab hA hC hSpecA hSpecC Q R hχ)
      (norm_nonneg _)
  dsimp only at he
  apply he.trans
  apply (mul_le_mul_of_nonneg_left
    (hn.trans
          (mul_le_mul_of_nonneg_left hδ (by positivity))) (by positivity)).trans_eq
  ring
end

section
/-! Degree-independent complex-neighborhood bounds for the actual reciprocal polynomials. -/

open Polynomial

section ChebyshevPerturbation
variable {R : Type*} [Ring R] [Algebra ℝ R]

variable (x : R) (f : ℕ → R) (y : R) (n : ℕ)

def matrixChebyshevT : R := aeval x (Chebyshev.T ℝ (n : ℤ))
def matrixChebyshevU (n : ℤ) : R := aeval x (Chebyshev.U ℝ n)

theorem matrixChebyshevT_recurrence :
    matrixChebyshevT x (n + 2) = 2 * x * matrixChebyshevT x (n + 1) - matrixChebyshevT x n := by
  unfold matrixChebyshevT
  rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by omega, Chebyshev.T_add_two]
  simp [map_ofNat]

theorem matrixChebyshevU_recurrence (n : ℤ) :
    matrixChebyshevU x (n + 1) = 2 * x * matrixChebyshevU x n - matrixChebyshevU x (n - 1) := by
  unfold matrixChebyshevU
  rw [Chebyshev.U_add_one]
  simp [map_ofNat]

/-- The forcing term for Chebyshev polynomials at two possibly noncommuting matrices. -/
def chebyshevForcing (j : ℕ) : R :=
  if j = 0 then y - x else 2 * (y - x) * matrixChebyshevT y j

def chebyshevResponse : R :=
  ∑ j ∈ Finset.range n, matrixChebyshevU x ((n : ℤ) - 1 - j) * f j

theorem chebyshevResponse_recurrence :
    chebyshevResponse x f (n + 2) =
      2 * x * chebyshevResponse x f (n + 1) - chebyshevResponse x f n + f (n + 1) := by
  unfold chebyshevResponse
  push_cast
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  push_cast
  simp only [show (n : ℤ) + 2 - 1 - n = 1 by ring,
    show (n : ℤ) + 2 - 1 - (n + 1) = 0 by ring,
    show (n : ℤ) + 1 - 1 - n = 0 by ring]
  simp only [matrixChebyshevU, Chebyshev.U_zero, Chebyshev.U_one,
    map_one, map_mul, map_ofNat, aeval_X, one_mul]
  change (∑ j ∈ Finset.range n, matrixChebyshevU x ((n : ℤ) + 2 - 1 - j) * f j) +
    2 * x * f n + f (n + 1) =
    2 * x * ((∑ j ∈ Finset.range n, matrixChebyshevU x ((n : ℤ) + 1 - 1 - j) * f j) + f n) -
      ∑ j ∈ Finset.range n, matrixChebyshevU x ((n : ℤ) - 1 - j) * f j + f (n + 1)
  have hindex (j : ℕ) : (n : ℤ) + 2 - 1 - j = ((n : ℤ) + 1 - 1 - j) + 1 := by ring
  simp_rw [hindex, matrixChebyshevU_recurrence]
  have hindex' (j : ℕ) : (n : ℤ) + 1 - 1 - j - 1 = (n : ℤ) - 1 - j := by ring
  simp_rw [hindex']
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  noncomm_ring

/-- Exact discrete variation of constants; no commutativity of the two arguments is assumed. -/
theorem matrixChebyshevT_perturbation_identity :
    matrixChebyshevT y n - matrixChebyshevT x n =
      chebyshevResponse x (chebyshevForcing x y) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [matrixChebyshevT, chebyshevResponse]
  | one => simp [matrixChebyshevT, chebyshevResponse, chebyshevForcing, matrixChebyshevU]
  | more n hn hn1 =>
    rw [matrixChebyshevT_recurrence, matrixChebyshevT_recurrence,
      chebyshevResponse_recurrence, ← hn, ← hn1]
    simp only [chebyshevForcing, show n + 1 ≠ 0 by omega, ↓reduceIte]
    noncomm_ring

end ChebyshevPerturbation

section
variable (u : ℕ → ℝ) (η δ : ℝ) (hη : 0 < η) (hη1 : η < 1)

/-- A finite positive weighted geometric constant; it is independent of polynomial degree. -/
def perturbationConstant : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * η ^ k

include hη hη1

theorem perturbationConstant_pos :
    0 < perturbationConstant η := by
  have hs : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * η ^ k) := by
    simpa using RoughRegime.SeriesBounds.weighted_geometric_summable 1 hη hη1
  unfold perturbationConstant
  apply hs.tsum_pos (fun k => by positivity) 0
  simp

theorem weighted_convolution_le_constant {n : ℕ} :
    (∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * η ^ (n - j)) ≤ perturbationConstant η := by
  have hs : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * η ^ k) := by
    simpa using RoughRegime.SeriesBounds.weighted_geometric_summable 1 hη hη1
  rw [← Finset.sum_range_reflect]
  have he (j : ℕ) (hj : j ∈ Finset.range n) : n - (n - 1 - j) = j + 1 := by
    have := Finset.mem_range.mp hj
    omega
  calc
    _ = ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) * η ^ (j + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [*]
    _ ≤ ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) * η ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [pow_succ]
      calc
        _ = (((j + 1 : ℕ) : ℝ) * η ^ j) * η := by ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left hη1.le (by positivity)
        _ = _ := by ring
    _ ≤ _ := hs.sum_le_tsum (Finset.range n) (fun k hk => by positivity)

end

section ChebyshevNorm
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormOneClass R]

private theorem norm_two_ring : ‖(2 : R)‖ = 2 := by
  have h : (2 : R) = (2 : ℝ) • (1 : R) := by norm_num [Algebra.smul_def, map_ofNat]
  simp [*]

theorem matrixChebyshevU_norm_le {x : R} (hx : ∀ n, ‖matrixChebyshevT x n‖ ≤ 1) {n : ℕ} :
    ‖matrixChebyshevU x (n : ℤ)‖ ≤ (n : ℝ) + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [matrixChebyshevU]
  | one =>
    have hx1 : ‖x‖ ≤ 1 := by simpa [matrixChebyshevT] using hx 1
    simp only [matrixChebyshevU, Nat.cast_one, Chebyshev.U_one, map_mul, map_ofNat, aeval_X]
    trans ‖(2 : R)‖ * ‖x‖
    · exact norm_mul_le _ _
    trans 2
    · rw [norm_two_ring]; linarith
    norm_num
  | more n hn hn1 =>
    have he : matrixChebyshevU x ((n + 2 : ℕ) : ℤ) =
        2 * matrixChebyshevT x (n + 2) + matrixChebyshevU x (n : ℤ) := by
      unfold matrixChebyshevU matrixChebyshevT
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by omega, Chebyshev.U_eq_two_mul_T_add_U]
      simp [map_ofNat]
    rw [he]
    apply le_trans (norm_add_le _ _)
    apply le_trans (add_le_add (by simpa only [norm_two_ring] using norm_mul_le (2 : R) _) hn)
    grind

variable {x y : R} (hx : ∀ n, ‖matrixChebyshevT x n‖ ≤ 1) {η δ : ℝ} (hη : 0 < η)
  (hη1 : η < 1) (hδ : 0 ≤ δ) (hsmall : 4 * δ * perturbationConstant η ≤ 1)
  (hd : ‖y - x‖ ≤ δ) (n : ℕ)
include hδ hd

include hx

theorem matrixChebyshevT_norm_volterra :
    ‖matrixChebyshevT y n‖ ≤ 1 + 2 * δ *
      ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * ‖matrixChebyshevT y j‖ := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      ‖matrixChebyshevU x ((n : ℤ) - 1 - j) * chebyshevForcing x y j‖ ≤
        2 * δ * (((n - j : ℕ) : ℝ) * ‖matrixChebyshevT y j‖) := by
    have hjn := Finset.mem_range.mp hj
    have hi : (n : ℤ) - 1 - j = ((n - 1 - j : ℕ) : ℤ) := by omega
    have hn : ((n - 1 - j : ℕ) : ℝ) + 1 = ((n - j : ℕ) : ℝ) := by
      exact_mod_cast (show n - 1 - j + 1 = n - j by omega)
    rw [hi]
    calc
      _ ≤ ‖matrixChebyshevU x ((n - 1 - j : ℕ) : ℤ)‖ *
          ‖chebyshevForcing x y j‖ := norm_mul_le _ _
      _ ≤ (((n - 1 - j : ℕ) : ℝ) + 1) *
          (2 * δ * ‖matrixChebyshevT y j‖) :=
        mul_le_mul (matrixChebyshevU_norm_le hx) (by
            unfold chebyshevForcing
            split_ifs with hj
            · subst j
              simpa [matrixChebyshevT] using hd.trans (show δ ≤ 2 * δ by linarith)
            · apply le_trans (norm_mul_le _ _)
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              exact (norm_mul_le _ _).trans (by rw [norm_two_ring]; gcongr))
          (norm_nonneg _) (by positivity)
      _ = _ := by grind
  have he : matrixChebyshevT y n = matrixChebyshevT x n +
      chebyshevResponse x (chebyshevForcing x y) n := by
    exact sub_eq_iff_eq_add'.mp (matrixChebyshevT_perturbation_identity x y n)
  rw [he]
  apply le_trans (norm_add_le _ _)
  apply le_trans (add_le_add (hx n) (norm_sum_le _ _))
  apply LE.le.trans_eq (add_le_add (le_refl 1) (Finset.sum_le_sum hterm))
  rw [Finset.mul_sum]

include hη hη1 hsmall

/-- Uniform exponential control in a fixed noncommutative neighborhood of a bounded
Chebyshev center. The radius depends on `η`, never on the polynomial degree. -/
theorem matrixChebyshevT_neighborhood_bound :
    η ^ n * ‖matrixChebyshevT y n‖ ≤ 2 :=
  by
    let u := fun n => ‖matrixChebyshevT y n‖
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
          η ^ n * (((n - j : ℕ) : ℝ) * u j) ≤
            2 * (((n - j : ℕ) : ℝ) * η ^ (n - j)) := by
        have hjn := Finset.mem_range.mp hj
        have hp : η ^ n = η ^ (n - j) * η ^ j := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hjn)]
        calc
          _ = (((n - j : ℕ) : ℝ) * η ^ (n - j)) * (η ^ j * u j) := by grind
          _ ≤ _ :=
            mul_le_mul_of_nonneg_left (ih j hjn) (by positivity)
          _ = _ := by ring
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left ((matrixChebyshevT_norm_volterra hx hδ hd) n) (pow_nonneg hη.le n)
        _ = η ^ n + 2 * δ * ∑ j ∈ Finset.range n,
            η ^ n * (((n - j : ℕ) : ℝ) * u j) := by rw [← Finset.mul_sum]; ring
        _ ≤ _ :=
          add_le_add (pow_le_one₀ hη.le hη1.le) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity))
        _ = 1 + 4 * δ * ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * η ^ (n - j) := by
          rw [← Finset.mul_sum]
          ring
        _ ≤ _ :=
          add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left
            (weighted_convolution_le_constant η hη hη1) (show (0 : ℝ) ≤ 4 * δ by positivity))
        _ ≤ 2 := by linarith

end ChebyshevNorm

section PowerSeriesBounds
variable {R I : Type*} [NormedCommRing R] [NormOneClass R] [DecidableEq I]

/-- Finite Cauchy products preserve a common geometric envelope in any normed
commutative ring, including the complexified matrix entries. -/
theorem powerSeries_prod_geometric_bound (s : Finset I) (f : I → PowerSeries R)
    {q B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ∀ k, ‖PowerSeries.coeff k (f i)‖ ≤ B * q ^ k) (k : ℕ) :
    ‖PowerSeries.coeff k (∏ i ∈ s, f i)‖ ≤
      B ^ s.card * ((k + 1 : ℕ) : ℝ) ^ s.card * q ^ k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul, PowerSeries.coeff_one]
    split_ifs with hk
    · subst k; simp
    · simp only [norm_zero]; positivity
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_comm]
    rw [PowerSeries.coeff_mul]
    simpa only [RoughRegime.SeriesBounds.convolution, Finset.card_insert_of_notMem ha,
      pow_succ] using RoughRegime.SeriesBounds.convolution_coefficient_bound hq
          (by positivity) hB
          (fun j => ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) j)
          (hf a (Finset.mem_insert_self ..))

end PowerSeriesBounds

section ComplexMatrices

open RoughRegime.Upper RoughRegime.MatrixUpper RoughRegime.MatrixDeterminant
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

section
variable (lo hi : ℝ) (hlo : 0 < lo) (hlt : lo < hi) (A B : Matrix n n ℂ)
  (hA : A.IsHermitian) (hSpec : spectrum ℝ A ⊆ Set.Icc lo hi) (k : ℕ)

def normalizeMatrix : Matrix n n ℂ :=
  (intervalHalfWidth lo hi)⁻¹ • (A - intervalCenter lo hi • 1)

theorem normalizedChebyshev_aeval_complex :
    aeval A (normalizedChebyshev lo hi k) = matrixChebyshevT (normalizeMatrix lo hi A) k := by
  rw [normalizedChebyshev, aeval_comp]
  congr 1
  simp [normalizeMatrix, Algebra.smul_def]

include hlo hlt hA hSpec in
theorem normalizedChebyshev_complex_center_bound :
    ‖matrixChebyshevT (normalizeMatrix lo hi A) k‖ ≤ 1 := by
  rw [← normalizedChebyshev_aeval_complex]
  rw [← cfc_polynomial _ A (Matrix.isHermitian_iff_isSelfAdjoint.mp hA)]
  apply norm_cfc_le (by norm_num)
  intro x hx
  rw [normalizedChebyshev_eval, Real.norm_eq_abs]
  exact RoughRegime.Upper.chebyshev_abs_le_one
    (interval_argument_mem hlo hlt (hSpec hx))

theorem normalizeMatrix_sub :
    normalizeMatrix lo hi B - normalizeMatrix lo hi A =
      (intervalHalfWidth lo hi)⁻¹ • (B - A) := by
  simp only [normalizeMatrix, ← smul_sub]
  simp

theorem matrix_entry_norm_le_l2 (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ n := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e]
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A
  have hi := PiLp.norm_apply_le (T e) i
  have hentry : (T e) i = A i j := by
    simp [T, e, Matrix.toEuclideanCLM_toLp, EuclideanSpace.single, Matrix.mulVec, dotProduct]
  rw [hentry] at hi
  exact hi.trans (by simpa [he, T, Matrix.l2_opNorm_toEuclideanCLM] using
    (T.le_opNorm e))

/-- The complex kernel is evaluated at arbitrary, possibly nonnormal matrices. -/
def complexKernelSeries : Matrix n n (PowerSeries ℂ) :=
  fun i j => PowerSeries.mk (fun k => (aeval A (kernelCoefficientPolynomial lo hi k)) i j)

include hlo hlt hA hSpec

end

section
variable {K L : Matrix n n (PowerSeries ℂ)} {q B : ℝ} (hq : 0 < q) (hq1 : q < 1)
  (hB : 0 ≤ B) (hK : ∀ i j k, ‖PowerSeries.coeff k (K i j)‖ ≤ B * q ^ k)
include hq hB hK

include hq1

/-- A finite combined-index inverse/determinant truncation admits a common
degree-independent bound whenever its entries share a geometric envelope. -/
theorem combined_truncation_uniform_bound
    (hL : ∀ i j k, ‖PowerSeries.coeff k (L i j)‖ ≤ B * q ^ k)
    {i j : n} {m : ℕ} :
    ‖∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k (K i j * L.det)‖ ≤
      ((Fintype.card (Equiv.Perm n) : ℝ) * B ^ (Fintype.card n + 1)) *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (Fintype.card n + 1) * q ^ k := by
  let A := (Fintype.card (Equiv.Perm n) : ℝ) * B ^ (Fintype.card n + 1)
  have hcoeff (k : ℕ) : ‖PowerSeries.coeff k (K i j * L.det)‖ ≤
      A * ((k + 1 : ℕ) : ℝ) ^ (Fintype.card n + 1) * q ^ k := by
    rw [mul_comm, PowerSeries.coeff_mul]
    have determinant_series_coefficient_bound (k : ℕ) :
        ‖PowerSeries.coeff k L.det‖ ≤
          (Fintype.card (Equiv.Perm n) : ℝ) * B ^ Fintype.card n *
            ((k + 1 : ℕ) : ℝ) ^ Fintype.card n * q ^ k := by
      rw [Matrix.det_apply, map_sum]
      apply le_trans (norm_sum_le _ _)
      simp [*]
      calc
        _ ≤ ∑ _σ : Equiv.Perm n,
            B ^ Fintype.card n * ((k + 1 : ℕ) : ℝ) ^ Fintype.card n * q ^ k := by
          apply Finset.sum_le_sum
          intro σ hσ
          simpa using powerSeries_prod_geometric_bound Finset.univ (fun i => L (σ i) i) hq hB
            (fun i hi => hL _ _ ) k
        _ = _ := by simp [mul_assoc]
    simpa [RoughRegime.SeriesBounds.convolution, A, pow_succ, mul_assoc] using RoughRegime.SeriesBounds.convolution_coefficient_bound
        hq (by positivity) hB determinant_series_coefficient_bound (hK i j)
  have hs := (RoughRegime.SeriesBounds.weighted_geometric_summable (Fintype.card n + 1) hq hq1).mul_left A
  apply le_trans (norm_sum_le _ _)
  apply le_trans (Finset.sum_le_sum (fun k hk => hcoeff k))
  calc
    _ ≤ ∑' k : ℕ, A * (((k + 1 : ℕ) : ℝ) ^ (Fintype.card n + 1) * q ^ k) := by
      simpa only [mul_assoc] using hs.sum_le_tsum (Finset.range (m + 1)) (fun k hk => by positivity)
    _ = _ := by rw [tsum_mul_left]

end

section
variable {lo hi : ℝ} {p : ℝ[X]} {A : Matrix n n ℂ} (k : ℕ) (i j : n)

theorem variableMatrix_power_eval_complex :
    MvPolynomial.eval₂ Complex.ofRealHom (fun ij : n × n => A ij.1 ij.2)
      ((variableMatrix n ^ k) i j) = (A ^ k) i j := by
  induction k generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, ih]
    simp [variableMatrix]

theorem matrixEntryPolynomial_eval_complex :
    MvPolynomial.eval₂ Complex.ofRealHom (fun ij : n × n => A ij.1 ij.2)
      (matrixEntryPolynomial p i j) = (aeval A p) i j := by
  rw [Polynomial.aeval_eq_sum_range]
  unfold matrixEntryPolynomial
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    variableMatrix_power_eval_complex, Matrix.sum_apply, Matrix.smul_apply]
  rfl

theorem variableKernelSeries_eval_complex :
    (PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom (fun ij : n × n => A ij.1 ij.2))).mapMatrix
      (variableKernelSeries lo hi (n := n)) = complexKernelSeries lo hi A := by
  ext i j k
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, PowerSeries.coeff_map]
  simp only [variableKernelSeries, complexKernelSeries, PowerSeries.coeff_mk]
  exact matrixEntryPolynomial_eval_complex i j

end

/-- Complexification of real matrices preserves the real functional calculus. -/
def ofRealMatrixStarAlgHom : Matrix n n ℝ →⋆ₐ[ℝ] Matrix n n ℂ :=
  { Complex.ofRealHom.mapMatrix with
    commutes' := by
      intro a
      ext i j
      change ((if i = j then a else 0 : ℝ) : ℂ) = if i = j then (a : ℂ) else 0
      split_ifs <;> simp
    map_star' := by
      intro A
      ext i j
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] }

theorem complexify_matrix_spectrum {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    spectrum ℝ (A.map Complex.ofReal) = spectrum ℝ A := by
  exact (Matrix.isHermitian_iff_isSelfAdjoint.mp hA).map_spectrum_real (ofRealMatrixStarAlgHom (n := n))
    (by
      intro A B h
      ext i j
      exact Complex.ofReal_injective (congrArg (fun M : Matrix n n ℂ => M i j) h))
    (ofRealMatrixStarAlgHom (n := n)).toAlgHom.toLinearMap.continuous_of_finiteDimensional

end ComplexMatrices

section ComplexFreeCoordinates

open RoughRegime.Upper RoughRegime.MatrixDeterminant
variable {r : ℕ} [NeZero r]

def complexParentValuation (A C : Matrix (Fin r) (Fin r) ℂ) : parentInverseVariables r → ℂ
  | Sum.inl ij => A ij.1 ij.2
  | Sum.inr ⟨_, ij⟩ => C ij.1 ij.2

theorem eval_renamed_series_complex {V W : Type*} (f : V → W) (values : W → ℂ)
    (P : PowerSeries (MvPolynomial V ℝ)) :
    PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom values)
      (PowerSeries.map (MvPolynomial.rename f).toRingHom P) =
      PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom (values ∘ f)) P := by
  ext k
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact MvPolynomial.eval₂_rename _ _ _ _

variable (lo hi : ℝ) (A C : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r)

theorem inverseVariableSeries_eval_complex :
    PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom (complexParentValuation A C))
      (inverseVariableSeries r (fun _ : Fin 1 => r) lo hi i j) = complexKernelSeries lo hi A i j := by
  rw [inverseVariableSeries, eval_renamed_series_complex]
  exact congrArg (fun K => K i j) (variableKernelSeries_eval_complex)

theorem parentInverseEntryPolynomial_eval_complex
    (m : ℕ) :
    MvPolynomial.eval₂ Complex.ofRealHom (complexParentValuation A C)
      (parentInverseEntryPolynomial lo hi m i j) =
      ((intervalGeometricMean lo hi ^ (r + 1))⁻¹ : ℝ) *
        ∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff k (complexKernelSeries lo hi A i j * (complexKernelSeries lo hi C).det) := by
  have he : PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom (complexParentValuation A C))
      (combinedVariableSeries (fun _ : Fin 1 => r) lo hi i j) =
      complexKernelSeries lo hi A i j * (complexKernelSeries lo hi C).det := by
    have determinantVariableSeries_eval_complex :
        PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom (complexParentValuation A C))
          (determinantVariableSeries r (fun _ : Fin 1 => r) lo hi 0) =
          (complexKernelSeries lo hi C).det := by
      rw [determinantVariableSeries, eval_renamed_series_complex]
      change PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom (fun ij : Fin r × Fin r => C ij.1 ij.2))
        (variableKernelSeries lo hi).det = _
      rw [RingHom.map_det, variableKernelSeries_eval_complex]
    simp only [combinedVariableSeries, map_mul, map_prod, inverseVariableSeries_eval_complex,
      determinantVariableSeries_eval_complex, Fin.prod_univ_one]
  simp only [parentInverseEntryPolynomial, truncationEntryPolynomial, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_sum, combinedCoefficientPolynomial]
  simp only [Fin.sum_univ_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hc := congrArg (fun P => PowerSeries.coeff k P) he
  rw [PowerSeries.coeff_map] at hc
  exact hc

end ComplexFreeCoordinates

section PolynomialBounds
variable {V : Type*} [Fintype V] [DecidableEq V]

variable (P : MvPolynomial V ℝ) {z : V → ℂ} (R : ℝ) (hR : 0 ≤ R)

/-- A concrete finite coefficient envelope for a real polynomial on a complex coordinate ball. -/
def polynomialCoordinateBound : ℝ :=
  ∑ α ∈ P.support, ‖P.coeff α‖ * ∏ j : V, R ^ α j

include hR

theorem polynomialCoordinateBound_nonneg :
    0 ≤ polynomialCoordinateBound P R := by
  unfold polynomialCoordinateBound
  positivity

theorem polynomial_complex_coordinate_bound
    (hz : ∀ j, ‖z j‖ ≤ R) :
    ‖MvPolynomial.eval₂ Complex.ofRealHom z P‖ ≤ polynomialCoordinateBound P R := by
  rw [MvPolynomial.eval₂_eq']
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro α hα
  rw [norm_mul, norm_prod]
  change ‖(P.coeff α : ℂ)‖ * ∏ j : V, ‖z j ^ α j‖ ≤ _
  rw [Complex.norm_real]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.prod_le_prod₀ (fun j hj => norm_nonneg _)
  intro j hj
  rw [norm_pow]
  bound

end PolynomialBounds

section CoordinateOperators

variable (r : ℕ) [NeZero r]

def currentCoordinateMatrix : (incrementVariables r → ℂ) →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ where
  toFun z i j := z (Sum.inl (Sum.inl (i, j)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def parentCoordinateMatrix : (incrementVariables r → ℂ) →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ where
  toFun z i j := z (Sum.inl (Sum.inr ⟨0, (i, j)⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def currentCoordinateCLM : (incrementVariables r → ℂ) →L[ℂ] Matrix (Fin r) (Fin r) ℂ :=
  (currentCoordinateMatrix r).toContinuousLinearMap

def parentCoordinateCLM : (incrementVariables r → ℂ) →L[ℂ] Matrix (Fin r) (Fin r) ℂ :=
  (parentCoordinateMatrix r).toContinuousLinearMap

open RoughRegime.Upper

end CoordinateOperators

section ActualDerivatives

open RoughRegime.Upper RoughRegime.ComplexDerivativeBridge
variable {r : ℕ} [NeZero r]

/-- The paper's free moment polynomial after the canonical finite coordinate enumeration. -/
def incrementFinPolynomial (lo hi : ℝ) (T : Matrix (Fin r) (Fin r) ℝ)
    (y : ℝ) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin (Fintype.card (incrementVariables r))) ℝ :=
  MvPolynomial.rename (Fintype.equivFin (incrementVariables r))
    (incrementEntryPolynomial lo hi T y m i)

variable (u : incrementVariables r → ℝ)

def currentRealCoordinateMatrix : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => u (Sum.inl (Sum.inl (i, j)))

def parentRealCoordinateMatrix : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => u (Sum.inl (Sum.inr ⟨0, (i, j)⟩))

end ActualDerivatives
end

end NearlyMinimax
