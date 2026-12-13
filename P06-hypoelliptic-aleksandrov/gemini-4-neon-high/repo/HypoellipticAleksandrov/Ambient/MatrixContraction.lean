module

public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Geometry.EuclideanBall.Basic
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Entrywise matrix contraction

This module defines the entrywise Frobenius contraction used by the
time--velocity operator and relates it to matrix trace when the second matrix
is symmetric.
-/

@[expose] public section

open scoped BigOperators

namespace HypoellipticAleksandrov
open PDE Finset

variable {d : ℕ}

/-- The entrywise Frobenius contraction of two real square matrices. -/
def matrixContraction (A H : Mat d) : ℝ :=
  ∑ i, ∑ j, A i j * H i j

/-- The contraction with a zero right factor vanishes. -/
@[simp]
theorem matrixContraction_zero_right (A : Mat d) :
    matrixContraction A 0 = 0 := by
  simp [matrixContraction]

/-- The contraction is additive in its left factor. -/
@[simp]
theorem matrixContraction_add_left (A B H : Mat d) :
    matrixContraction (A + B) H =
      matrixContraction A H + matrixContraction B H := by
  simp [matrixContraction, add_mul, sum_add_distrib]

/-- The contraction is additive in its right factor. -/
@[simp]
theorem matrixContraction_add_right (A H K : Mat d) :
    matrixContraction A (H + K) =
      matrixContraction A H + matrixContraction A K := by
  simp [matrixContraction, mul_add, sum_add_distrib]

/-- The contraction is homogeneous in its left factor. -/
@[simp]
theorem matrixContraction_smul_left (c : ℝ) (A H : Mat d) :
    matrixContraction (c • A) H = c * matrixContraction A H := by
  simp [matrixContraction, smul_eq_mul, mul_assoc, mul_sum]

/-- The contraction is homogeneous in its right factor. -/
@[simp]
theorem matrixContraction_smul_right (c : ℝ) (A H : Mat d) :
    matrixContraction A (c • H) = c * matrixContraction A H := by
  simp [matrixContraction, smul_eq_mul, mul_left_comm, mul_sum]

/-- Negating the right factor negates the contraction. -/
@[simp]
theorem matrixContraction_neg_right (A H : Mat d) :
    matrixContraction A (-H) = -matrixContraction A H := by
  simp [matrixContraction]

/-- For a symmetric right factor, entrywise contraction equals the trace product. -/
theorem matrixContraction_eq_trace_mul_of_isSymm
    (A H : Mat d) (hH : H.IsSymm) :
    matrixContraction A H = (A * H).trace := by
  unfold matrixContraction
  calc
    (∑ i, ∑ j, A i j * H i j) = ∑ i, ∑ j, A i j * H j i := by
      refine sum_congr rfl ?_
      intro i _hi
      refine sum_congr rfl ?_
      intro j _hj
      rw [hH.apply j i]
    _ = (A * H).trace := rfl

end HypoellipticAleksandrov
