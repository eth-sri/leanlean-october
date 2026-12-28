module

public import PottsDiscontinuity.BetheAnsatz.Defs
public import PottsDiscontinuity.SixVertex.TransferMatrix

/-!
# Coordinates, nonzero amplitudes, and the full-matrix/block bridge

The paper's positions `1,...,N` are our increasing `Fin N` positions plus one.
The resulting uniform phase is exactly `exp(i ∑j p_j)`, independently of the state.
The block-extension identity below is linear algebra for arbitrary vectors; it does not
assert the Bethe Ansatz for an unproved particle sector.
-/

@[expose] public section

open Finset Complex Matrix

namespace PottsDiscontinuity.BetheAnsatz

open SixVertex

theorem planeWave_add_one {n : ℕ} (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℤ) :
    planeWave p σ (fun k => x k + 1) = (∏ j, z (p j)) * planeWave p σ x := by
  have h : ∀ k, Complex.exp (I * (p (σ k)) * (x k + 1 : ℤ)) =
      z (p (σ k)) * Complex.exp (I * (p (σ k)) * (x k)) := by
    intro k
    rw [z, ← Complex.exp_add]
    push_cast
    ring
  unfold planeWave
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Equiv.prod_comp σ fun j => z _]

theorem prod_z_eq_exp_sum {n : ℕ} (p : Fin n → ℝ) :
    (∏ j, z (p j)) = Complex.exp (I * (∑ j, p j)) := by
  simp_all [z, Complex.exp_sum, Finset.mul_sum]

/-- Adding one to every coordinate multiplies the wave by `exp(i ∑j p_j)`.
This is the exact normalization relating zero-based and one-based positions. -/
theorem coordinateWave_add_one {n : ℕ} (Δ : ℝ) (p : Fin n → ℝ)
    (x : Fin n → ℤ) :
    coordinateWave Δ p (fun k => x k + 1) =
      Complex.exp (I * (∑ j, p j)) * coordinateWave Δ p x := by
  grind [coordinateWave, planeWave_add_one, prod_z_eq_exp_sum, Finset.mul_sum]

/-- Evaluation of the full matrix on a zero-extended vector agrees with the block action. -/
theorem mulVec_extendByZero_apply {N n : ℕ} (c : ℝ) (v : State N n → ℂ)
    (x : State N n) :
    ((transferMatrix N c).map (algebraMap ℝ ℂ) *ᵥ extendByZero v) x.1 =
      ((transferBlock N c n).map (algebraMap ℝ ℂ) *ᵥ v) x := by
  classical
  apply Finset.sum_congr_set {y : Finset (Fin N) | y.card = n}
  · simp_all [transferBlock_apply, extendByZero]
  simp_all

end PottsDiscontinuity.BetheAnsatz
