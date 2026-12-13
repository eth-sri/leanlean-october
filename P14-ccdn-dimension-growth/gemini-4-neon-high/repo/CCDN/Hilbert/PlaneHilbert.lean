/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredIntersection
import CCDN.ForMathlib.LinearMap
import CCDN.ForMathlib.MvPolynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The exact affine Hilbert function of a principal plane equation. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem principal_filtered_finrank {K σ : Type*} [Field K] [Finite σ]
    (f : MvPolynomial σ K) (hf : f ≠ 0) {N : ℕ} (hN : f.totalDegree ≤ N) :
    Module.finrank K (filteredCoordinateSpace (Ideal.span {f}) N) +
      Module.finrank K (restrictTotalDegree σ K (N - f.totalDegree)) =
      Module.finrank K (restrictTotalDegree σ K N) := by
  let φ := (Ideal.Quotient.mkₐ K (Ideal.span {f})).toLinearMap
  have hk : restrictTotalDegree σ K N ⊓ φ.ker = filteredMultiples f N := by
    ext x; constructor
    · rintro ⟨hx, hz⟩
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
      refine (mem_filteredMultiples f (f * u) N).mpr ⟨u, ?_, rfl⟩
      by_cases hu : u = 0
      · simp [hu]
      · have := (mem_restrictTotalDegree _ _ _).mp hx; rw [totalDegree_mul_of_isDomain hf hu] at this; omega
    · intro hx; obtain ⟨u, _, rfl⟩ := (mem_filteredMultiples f x N).mp hx
      exact ⟨filteredMultiples_le_degree f hN hx,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right f u))⟩
  have h := φ.finrank_map_add_finrank_inf_ker (restrictTotalDegree σ K N)
  rwa [hk, filteredMultiples_finrank f hf] at h

theorem finrank_restrictTotalDegree_two {K : Type*} [Field K] (N : ℕ) :
    Module.finrank K (restrictTotalDegree (Fin 2) K N) = (N + 2).choose 2 := by
  rw [finrank_restrictTotalDegree]; simp only [Fintype.card_fin]; rw [Nat.add_comm 2 N, Nat.choose_symm_add]

lemma two_mul_choose_add_two (n : ℕ) : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2
  norm_num [Nat.descFactorial_succ] at h; nlinarith

theorem principal_plane_hilbert_function {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) (hf : f ≠ 0) {N : ℕ} (hN : f.totalDegree ≤ N) :
    (Module.finrank K (filteredCoordinateSpace (Ideal.span {f}) N) : ℤ) =
      (f.totalDegree : ℤ) * N + ((f.totalDegree : ℤ) - f.totalDegree.choose 2) := by
  have h := principal_filtered_finrank f hf hN
  rw [finrank_restrictTotalDegree_two, finrank_restrictTotalDegree_two] at h
  have hsum : (Module.finrank K (filteredCoordinateSpace (Ideal.span {f}) N) : ℤ) +
      ((N - f.totalDegree + 2).choose 2 : ℤ) = ((N + 2).choose 2 : ℤ) := by exact_mod_cast h
  have hc0 : (2 : ℤ) * ((N + 2).choose 2 : ℤ) = ((N : ℤ) + 2) * (N + 1) := by
    exact_mod_cast two_mul_choose_add_two N
  have hc1 : (2 : ℤ) * ((N - f.totalDegree + 2).choose 2 : ℤ) =
      ((N : ℤ) - f.totalDegree + 2) * ((N : ℤ) - f.totalDegree + 1) := by
    exact_mod_cast two_mul_choose_add_two (N - f.totalDegree)
  have hc2 : (2 : ℤ) * (f.totalDegree.choose 2 : ℤ) = (f.totalDegree : ℤ) * ((f.totalDegree : ℤ) - 1) := by
    cases hd : f.totalDegree with
    | zero => simp
    | succ d =>
      have h2 := Nat.descFactorial_eq_factorial_mul_choose (d + 1) 2
      norm_num [Nat.descFactorial_succ] at h2
      have : (d : ℤ) * (d + 1) = 2 * ((d + 1).choose 2 : ℤ) := by exact_mod_cast h2
      push_cast; nlinarith
  nlinarith

end
end CCDN
