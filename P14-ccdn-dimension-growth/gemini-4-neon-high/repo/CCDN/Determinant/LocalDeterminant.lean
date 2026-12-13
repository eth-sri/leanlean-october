/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CCDN.Determinant.BlockDeterminant
import CCDN.Determinant.GramDeterminant

@[expose] public section

namespace CCDN

open Matrix

theorem pow_dvd_det_of_weighted_factorization {R : Type*} [CommRing R] {s N : ℕ}
    (U : Matrix (Fin s) (Fin N) R) (V : Matrix (Fin N) (Fin s) R)
    (p : R) (weight : Fin N → ℕ) (e : ℕ)
    (hV : ∀ i j, p ^ weight i ∣ V i j)
    (he : ∀ t : Fin s ↪o Fin N, e ≤ ∑ i, weight (t i)) :
    p ^ e ∣ (U * V).det := by
  classical
  rw [Matrix.det_mul_eq_sum_det_submatrix]
  refine Finset.dvd_sum fun t _ => ?_
  have hminor := prod_row_factors_dvd_det (V.submatrix t id) (fun i => p ^ weight (t i)) (fun i j => hV (t i) j)
  rw [Finset.prod_pow_eq_pow_sum] at hminor
  exact dvd_mul_of_dvd_right ((pow_dvd_pow p (he t)).trans hminor) _

def multiplicityExponent (s μ : ℕ) : ℕ := ∑ i : Fin s, i.val / μ

theorem multiplicity_pow_dvd_det_of_factorization {R : Type*} [CommRing R] {s N : ℕ}
    (U : Matrix (Fin s) (Fin N) R) (V : Matrix (Fin N) (Fin s) R)
    (p : R) (μ : ℕ) (hV : ∀ i j, p ^ (i.val / μ) ∣ V i j) :
    p ^ multiplicityExponent s μ ∣ (U * V).det :=
  pow_dvd_det_of_weighted_factorization U V p (fun i => i.val / μ) _ hV fun t =>
    Finset.sum_le_sum fun i _ => Nat.div_le_div_right <| by
      have hp : ∀ j (hj : j < s), j ≤ (t ⟨j, hj⟩).val := fun j => by
        induction j with
        | zero => intro; omega
        | succ j ih =>
          intro hj
          have := ih (by omega); have : (t ⟨j, by omega⟩).val < (t ⟨j + 1, hj⟩).val := t.strictMono (show (⟨j, by omega⟩ : Fin s) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
          omega
      exact hp i i.isLt

theorem multiplicityExponent_lower_bound (s μ : ℕ) (hμ : 0 < μ) :
    s ^ 2 ≤ 2 * μ * (multiplicityExponent s μ + s) := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s))) fun i _ =>
    (by have := Nat.mod_lt i.val hμ; have := Nat.mod_add_div i.val μ; omega : i.val ≤ μ * (i.val / μ) + (μ - 1))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hid : (∑ i : Fin s, i.val) * 2 = s * (s - 1) := by
    rw [Fin.sum_univ_eq_sum_range fun i => i, Finset.sum_range_id_mul_two]
  have hs : s * (s - 1) + s = s ^ 2 := by cases s <;> simp; ring
  unfold multiplicityExponent; nlinarith [show μ - 1 + 1 = μ by omega]

end CCDN
