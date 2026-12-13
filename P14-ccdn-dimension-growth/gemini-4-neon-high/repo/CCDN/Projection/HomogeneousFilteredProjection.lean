/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Hilbert.LinearProjectionFiltration
import Mathlib.Algebra.MvPolynomial.Monad

/-! A linear homogeneous projection of a homogeneous quotient is strict for the total-degree filtration. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma homogeneousComponent_aeval_linear {K σ τ : Type*} [Field K]
    (a : σ → MvPolynomial τ K) (ha : ∀ i, (a i).IsHomogeneous 1)
    (N : ℕ) (p : MvPolynomial σ K) :
    homogeneousComponent N (aeval a p) = aeval a (homogeneousComponent N p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial e c =>
    have hm := isHomogeneous_monomial c (rfl : e.degree = e.degree)
    have hm' : (aeval a (monomial e c)).IsHomogeneous e.degree := by simpa only [one_mul] using hm.aeval a ha
    rw [homogeneousComponent_of_mem hm, homogeneousComponent_of_mem hm']
    split_ifs <;> simp

theorem homogeneous_projection_filtered_lift
    {K σ τ : Type*} [Field K] [Fintype σ]
    (I : Ideal (MvPolynomial τ K)) (hI : IsHomogeneousIdeal I)
    (a : σ → MvPolynomial τ K) (ha : ∀ i, (a i).IsHomogeneous 1)
    (p : MvPolynomial σ K) (N : ℕ)
    (hp : projectionCoordinateMap I a p ∈ filteredCoordinateSpace I N) :
    ∃ q : MvPolynomial σ K, q.totalDegree ≤ N ∧
      projectionCoordinateMap I a q = projectionCoordinateMap I a p := by
  obtain ⟨f, hf, he⟩ := Submodule.mem_map.mp hp
  have hfd : f.totalDegree ≤ N := (mem_restrictTotalDegree _ _ _).mp hf
  have hmem : aeval a p - f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp <| by
    rw [map_sub]; change projectionCoordinateMap I a p - (Ideal.Quotient.mkₐ K I).toLinearMap f = 0; rw [he, sub_self]
  have htmem : (∑ i ∈ Finset.range (N + 1), homogeneousComponent i (aeval a p - f)) ∈ I :=
    I.sum_mem fun i _ => hI _ hmem i
  have htf : (∑ i ∈ Finset.range (N + 1), homogeneousComponent i f) = f := by
    conv_rhs => rw [← sum_homogeneousComponent (φ := f)]
    exact (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hfd 1)) fun i _ hnot =>
      homogeneousComponent_eq_zero i f (by simp only [Finset.mem_range] at hnot; omega)).symm
  have hsub : (∑ i ∈ Finset.range (N + 1), homogeneousComponent i (aeval a p - f)) =
      aeval a (∑ i ∈ Finset.range (N + 1), homogeneousComponent i p) - f := by
    simp only [map_sub, Finset.sum_sub_distrib, htf, map_sum, homogeneousComponent_aeval_linear a ha]
  rw [hsub] at htmem
  refine ⟨∑ i ∈ Finset.range (N + 1), homogeneousComponent i p,
    totalDegree_finsetSum_le fun i hi => (homogeneousComponent_isHomogeneous i p).totalDegree_le.trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), ?_⟩
  have ht := Ideal.Quotient.eq_zero_iff_mem.mpr htmem
  rw [map_sub, sub_eq_zero] at ht
  exact ht.trans he

end
end CCDN
