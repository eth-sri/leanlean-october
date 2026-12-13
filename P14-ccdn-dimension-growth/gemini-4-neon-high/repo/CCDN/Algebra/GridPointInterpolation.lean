/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredIntersection
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem grid_points_filtered_lower {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι] [DecidableEq ι]
    (I : Ideal (MvPolynomial σ K)) (S : Finset K)
    (z : ι → σ → K) (hz : Function.Injective z) (hzS : ∀ i j, z i j ∈ S)
    (hzI : ∀ i f, f ∈ I → eval (z i) f = 0) {N : ℕ} (hN : Fintype.card σ * (S.card - 1) ≤ N) :
    Fintype.card ι ≤ Module.finrank K (filteredCoordinateSpace I N) := by
  classical
  let sep (a : σ → K) : MvPolynomial σ K := ∏ j, ∏ t ∈ S.erase (a j), C ((a j - t)⁻¹) * (X j - C t)
  have hdeg (a : σ → K) (ha : ∀ j, a j ∈ S) : (sep a).totalDegree ≤ Fintype.card σ * (S.card - 1) := by
    refine (totalDegree_finsetProd Finset.univ fun j => ∏ t ∈ S.erase (a j), C ((a j - t)⁻¹) * (X j - C t)).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => S.card - 1) fun j _ => ?_).trans (by simp)
    refine (totalDegree_finsetProd (S.erase (a j)) fun t => C ((a j - t)⁻¹) * (X j - C t)).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 1) fun t _ => ?_).trans (by simp [Finset.card_erase_of_mem (ha j)])
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, Nat.zero_add]; exact (totalDegree_sub _ _).trans (by simp))
  have hev (a x : σ → K) (hx : ∀ j, x j ∈ S) : eval x (sep a) = if x = a then 1 else 0 := by
    rw [show sep a = _ from rfl, eval_prod]; split_ifs with h
    · subst x; exact Finset.prod_eq_one fun j _ => by
        rw [eval_prod]; exact Finset.prod_eq_one fun t ht => by
          simp only [eval_mul, eval_C, eval_sub, eval_X]; exact inv_mul_cancel₀ (sub_ne_zero.mpr (Finset.mem_erase.mp ht).1.symm)
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, hx j⟩) (by simp))
  let q := Ideal.Quotient.mkₐ K I
  let ψ : ι → (MvPolynomial σ K ⧸ I) →ₐ[K] K := fun i =>
    Ideal.Quotient.liftₐ I (aeval (z i)) fun f hf => by simpa only [aeval_eq_eval] using hzI i f hf
  let v : ι → filteredCoordinateSpace I N := fun j =>
    ⟨q (sep (z j)), ⟨sep (z j), (mem_restrictTotalDegree _ _ _).mpr ((hdeg (z j) (hzS j)).trans hN), rfl⟩⟩
  refine (Fintype.linearIndependent_iff.mpr fun c hc i => ?_).fintype_card_le_finrank (b := v)
  have he := congrArg (fun w : filteredCoordinateSpace I N => ψ i w.val) hc
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, ZeroMemClass.coe_zero, map_zero] at he
  change (∑ j, c j • eval (z i) (sep (z j))) = 0 at he
  simpa [hev _ _ (hzS i), hz.eq_iff] using he

end
end CCDN
