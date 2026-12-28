module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

section
variable (A : Matrix m n ℂ)

def operator : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
  A.toEuclideanLin.toContinuousLinearMap

omit [DecidableEq m] in
@[simp] theorem operator_apply (x : EuclideanSpace ℂ n) (i : m) :
    operator A x i = ∑ j, A i j * x j := rfl

def squaredNorm  := ‖operator A‖ ^ 2

end

section
variable (x : EuclideanSpace ℂ n)

def conjugateVector : EuclideanSpace ℂ n :=
  WithLp.toLp 2 (fun j => star (x j))

omit [Fintype n] [DecidableEq n] in
@[simp] theorem conjugateVector_apply (j : n) :
    conjugateVector x j = star (x j) := rfl

omit [DecidableEq n] in
@[simp] theorem norm_conjugateVector :
    ‖conjugateVector x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, conjugateVector_apply, norm_star]

end

variable (A : Matrix m n ℂ)

omit [DecidableEq m] in
theorem operator_conjugate_apply (x) :
    operator (fun i j => star (A i j)) x = conjugateVector (operator A (conjugateVector x)) := by
  ext i
  change ∑ j, star (A i j) * x j = star (∑ j, A i j * star (x j))
  simp

omit [DecidableEq m] in
theorem operator_conjugate_norm_le :
    ‖operator (fun i j => star (A i j))‖ ≤ ‖operator A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [operator_conjugate_apply, norm_conjugateVector]
  simpa  using (operator A).le_opNorm (conjugateVector x)

omit [DecidableEq m] in
theorem operator_conjugate_norm :
    ‖operator (fun i j => star (A i j))‖ = ‖operator A‖ := by
  apply le_antisymm (operator_conjugate_norm_le A)
  simpa only [star_star] using operator_conjugate_norm_le (fun i j => star (A i j))

theorem operator_conjTranspose_norm :
    ‖operator A.conjTranspose‖ = ‖operator A‖ := by
  rw [show operator A.conjTranspose = (operator A).adjoint by
      unfold operator
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]]
  exact ContinuousLinearMap.adjoint.norm_map _

theorem squaredNorm_transpose :
    squaredNorm A.transpose = squaredNorm A := by
  unfold squaredNorm
  have h := operator_conjugate_norm A.transpose
  change ‖operator A.conjTranspose‖ = ‖operator A.transpose‖ at h
  grind [operator_conjTranspose_norm]

theorem squaredNorm_reciprocity (B)
    (hrecip : ∀ i j, A i j = B j i) : squaredNorm A = squaredNorm B := by
  rw [show A = B.transpose by
      ext i j
      exact hrecip i j, squaredNorm_transpose]

omit [DecidableEq m] in
theorem energy_le_squaredNorm (c : n → ℂ) :
    ∑ i, ‖∑ j, A i j * c j‖ ^ 2 ≤ squaredNorm A * ∑ j, ‖c j‖ ^ 2 := by
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 c
  have h := (operator A).le_opNorm x
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  simpa only [squaredNorm, mul_pow, EuclideanSpace.norm_sq_eq, operator_apply, x] using hs
