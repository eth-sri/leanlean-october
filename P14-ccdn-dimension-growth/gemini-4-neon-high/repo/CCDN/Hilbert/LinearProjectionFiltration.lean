/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredIntersection
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-! Linear coordinate substitutions preserve the total-degree filtration. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma aeval_totalDegree_le {K σ τ : Type*} [Field K] [Fintype σ]
    (a : σ → MvPolynomial τ K) {m : ℕ} (ha : ∀ i, (a i).totalDegree ≤ m)
    (f : MvPolynomial σ K) : (aeval a f).totalDegree ≤ m * f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun e he => ?_
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add, Finsupp.prod_fintype _ _ (by simp)]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (ha i))).trans ?_)
  rw [← Finset.sum_mul, Nat.mul_comm]
  refine Nat.mul_le_mul_left m ?_
  rw [← Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)]
  exact le_totalDegree he

def projectionCoordinateMap {K σ τ : Type*} [Field K]
    (I : Ideal (MvPolynomial τ K)) (a : σ → MvPolynomial τ K) :
    MvPolynomial σ K →ₐ[K] (MvPolynomial τ K ⧸ I) :=
  (Ideal.Quotient.mkₐ K I).comp (aeval a)

lemma projectionCoordinateMap_filtered {K σ τ : Type*} [Field K] [Fintype σ]
    (I : Ideal (MvPolynomial τ K)) (a : σ → MvPolynomial τ K) (ha : ∀ i, (a i).totalDegree ≤ 1)
    {M : ℕ} (f : MvPolynomial σ K) (hf : f.totalDegree ≤ M) :
    projectionCoordinateMap I a f ∈ filteredCoordinateSpace I M :=
  Submodule.mem_map.mpr ⟨aeval a f, by rw [mem_restrictTotalDegree]; exact (aeval_totalDegree_le a ha f).trans (by simpa using hf), rfl⟩

theorem linear_projection_filtered_finrank_le {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ]
    (I : Ideal (MvPolynomial τ K)) (a : σ → MvPolynomial τ K) (ha : ∀ i, (a i).totalDegree ≤ 1) (M : ℕ) :
    Module.finrank K (filteredCoordinateSpace (RingHom.ker (projectionCoordinateMap I a)) M) ≤
      Module.finrank K (filteredCoordinateSpace I M) := by
  let ψ := projectionCoordinateMap I a
  let V := filteredCoordinateSpace (RingHom.ker ψ) M
  let T : V →ₗ[K] filteredCoordinateSpace I M :=
    ((Ideal.kerLiftAlg ψ).toLinearMap.comp V.subtype).codRestrict _ fun v => by
      obtain ⟨f, hf, he⟩ := Submodule.mem_map.mp v.2
      change Ideal.kerLiftAlg ψ v.1 ∈ filteredCoordinateSpace I M
      change (Ideal.Quotient.mk (RingHom.ker ψ)) f = v.1 at he
      rw [← he]; exact projectionCoordinateMap_filtered I a ha f ((mem_restrictTotalDegree _ _ _).mp hf)
  exact LinearMap.finrank_le_finrank_of_injective (f := T) fun _ _ h =>
    Subtype.ext (Ideal.kerLiftAlg_injective ψ (congrArg Subtype.val h))

end
end CCDN
