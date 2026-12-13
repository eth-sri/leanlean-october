/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.SingularTangent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity.Finset

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Module

theorem exists_origin_truncation_generators {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) :
    ∃ (r : ℕ → ℕ) (g : (k : ℕ) → Fin (r k) → MvPolynomial (Fin (n + 1)) K),
      (∀ k, r k = Module.finrank K (originLayer f k)) ∧
      (∀ k j, (g k j).IsHomogeneous k) ∧
      ∀ N u, ∃ c : (k : Fin N) → Fin (r k.val) → K,
        u - ∑ k : Fin N, ∑ j, c k j • g k.val j ∈
          Ideal.span {f} ⊔ idealOfVars (Fin (n + 1)) K ^ N := by
  classical
  have hlayer (k : ℕ) : ∃ g : Fin (Module.finrank K (originLayer f k)) → MvPolynomial (Fin (n + 1)) K,
      (∀ j, (g j).IsHomogeneous k) ∧
      ∀ u ∈ idealOfVars (Fin (n + 1)) K ^ k, ∃ c : Fin (Module.finrank K (originLayer f k)) → K,
        u - ∑ j, c j • g j ∈ originTruncationIdeal f k := by
    let b := Module.finBasis K (originLayer f k)
    let φ := Ideal.Quotient.mkₐ K (originTruncationIdeal f k)
    choose g hg he using fun j => Submodule.mem_map.mp ((originLayer_eq_homogeneousCoordinateSpace f k).le (b j).property)
    refine ⟨g, hg, fun u hu => ?_⟩
    let ubar : originLayer f k := ⟨φ u, Submodule.mem_map.mpr ⟨u, hu, rfl⟩⟩
    refine ⟨fun j => b.repr ubar j, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change φ (u - ∑ j, b.repr ubar j • g j) = 0
    rw [map_sub, map_sum]; simp only [map_smul]
    simp_rw [show ∀ j, φ (g j) = (b j).val from he]
    exact sub_eq_zero.mpr (by simpa only [Submodule.coe_sum, Submodule.coe_smul] using (congrArg Subtype.val (b.sum_repr ubar)).symm)
  choose g hg hspan using hlayer
  refine ⟨fun k => Module.finrank K (originLayer f k), g, fun _ => rfl, hg, fun N u => ?_⟩
  induction N with
  | zero => exact ⟨fun k => Fin.elim0 k, by simp⟩
  | succ N ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨p, hp, q, hq, he⟩ := Submodule.mem_sup.mp hc
    obtain ⟨b, hb⟩ := hspan N q hq
    refine ⟨Fin.lastCases b c, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc, Fin.val_last]
    convert (Ideal.span {f} ⊔ idealOfVars (Fin (n + 1)) K ^ (N + 1)).add_mem (Submodule.mem_sup_left hp) hb using 1
    linear_combination -he

end
end CCDN
