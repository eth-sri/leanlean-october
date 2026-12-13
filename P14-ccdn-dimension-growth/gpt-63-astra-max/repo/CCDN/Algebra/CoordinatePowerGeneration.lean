/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredIntersection

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- The degree filtration of the coordinate ring is multiplicative: a product of classes of
degree at most `m` and `n` has degree at most `m + n`. -/
lemma filteredCoordinateSpace_mul_mem {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) {m n : ℕ} {x y : MvPolynomial σ K ⧸ I}
    (hx : x ∈ filteredCoordinateSpace I m) (hy : y ∈ filteredCoordinateSpace I n) :
    x * y ∈ filteredCoordinateSpace I (m + n) := by
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hy
  apply Submodule.mem_map.mpr
  refine ⟨f * g, ?_, by simp⟩
  rw [mem_restrictTotalDegree] at hf hg ⊢
  exact (totalDegree_mul _ _).trans (Nat.add_le_add hf hg)

end
end CCDN
