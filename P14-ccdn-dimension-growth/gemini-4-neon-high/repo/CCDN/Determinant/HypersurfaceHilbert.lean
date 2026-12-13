/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.SingularTangent

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def hypersurfaceLayerBound (n μ k : ℕ) : ℕ :=
  (n + k).choose n - if μ ≤ k then (n + (k - μ)).choose n else 0

lemma hypersurfaceLayerBound_succ_zero (n μ : ℕ) :
    hypersurfaceLayerBound n (μ + 1) 0 = 1 := by
  simp [hypersurfaceLayerBound]

lemma hypersurfaceLayerBound_succ_succ (n μ k : ℕ) :
    hypersurfaceLayerBound (n + 1) (μ + 1) (k + 1) =
      (n + (k + 1)).choose n + hypersurfaceLayerBound (n + 1) μ k := by
  have hchoose : (n + 1 + (k + 1)).choose (n + 1) = (n + (k + 1)).choose n + (n + 1 + k).choose (n + 1) := by
    rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, Nat.choose_succ_succ', show n + 1 + k = n + (k + 1) by omega]
  unfold hypersurfaceLayerBound; rw [hchoose]
  by_cases hk : μ ≤ k
  · rw [ite_eq_left hk, ite_eq_left (by omega : μ + 1 ≤ k + 1), Nat.add_sub_add_right]
    have := Nat.choose_le_choose (n + 1) (show n + 1 + (k - μ) ≤ n + 1 + k by omega); omega
  · rw [ite_eq_right hk, ite_eq_right (by omega : ¬ μ + 1 ≤ k + 1)]; omega

theorem hypersurfaceLayerBound_le_mul_choose (n μ k : ℕ) :
    hypersurfaceLayerBound (n + 1) μ k ≤ μ * (n + k).choose n := by
  induction μ generalizing k with
  | zero => simp [hypersurfaceLayerBound]
  | succ μ ih =>
    cases k with
    | zero => simp [hypersurfaceLayerBound_succ_zero]
    | succ k =>
      rw [hypersurfaceLayerBound_succ_succ]
      have := (ih k).trans (Nat.mul_le_mul_left μ (Nat.choose_le_choose n (by omega : n + k ≤ n + (k + 1))))
      nlinarith

theorem originLayer_cumulative_le {K : Type*} [Field K] {n μ : ℕ}
    (f : MvPolynomial (Fin (n + 2)) K)
    (hf : f ∈ idealOfVars (Fin (n + 2)) K ^ μ)
    (hμ : homogeneousComponent μ f ≠ 0) (k : ℕ) :
    (∑ j : Fin (k + 1), Module.finrank K (originLayer f j.val)) ≤
      μ * (n + k + 1).choose (n + 1) := by
  calc _ ≤ ∑ j : Fin (k + 1), hypersurfaceLayerBound (n + 1) μ j.val :=
        Finset.sum_le_sum fun j _ => by
          unfold hypersurfaceLayerBound; split_ifs with hk
          · rw [Nat.choose_symm_add (a := n + 1), Nat.choose_symm_add (a := n + 1)]
            exact le_tsub_of_add_le_right (originLayer_hilbert_bound f hf hμ hk)
          · rw [Nat.sub_zero, Nat.choose_symm_add]; exact originLayer_finrank_le f j.val
    _ ≤ ∑ j : Fin (k + 1), μ * (n + j.val).choose n :=
        Finset.sum_le_sum fun j _ => hypersurfaceLayerBound_le_mul_choose n μ j.val
    _ = μ * (n + k + 1).choose (n + 1) := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range fun j => (n + j).choose n]
        simp_rw [Nat.add_comm n]; rw [Nat.sum_range_add_choose]; simp only [Nat.add_comm 1 n]

end
end CCDN
