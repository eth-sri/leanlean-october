/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.WholeDonorBoundary
public import VaughtConjecture.Knight.AmalgamatedBoundaryPlan

@[expose] public section

namespace VaughtConjecture.Knight.SemSchemeBoundaryInput
open AmalgamationPlan AmalgamatedBoundaryPlan Transform Value ExtOrd OrderedFaceBoundary
noncomputable section

export WholeDonorBoundary (faceMap faceMap_index faceMap_exhaustive faceMap_total)

abbrev Input {ι : Type*} [DecidableEq ι] {A : Finset ι} (s : Step A) (m nL nR : ℕ) :=
  WholeDonorBoundary.Input A (A.erase s.a) (A.erase s.b) s.plan m nL nR

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {s : Step A} {m nL nR : ℕ}
  (I : Input s m nL nR)

namespace Input
theorem proper (d : Cell I.boundary) : I.boundary.scope d ≠ A := fun h => by
  rcases (I.occupied_iff (I.boundary.cell_mem d)).mp ⟨d, rfl⟩ with hl | hr
  · change I.boundary.scope d ⊆ _ at hl; rw [h] at hl; exact Finset.notMem_erase s.a A (hl s.ha)
  · change I.boundary.scope d ⊆ _ at hr; rw [h] at hr; exact Finset.notMem_erase s.b A (hr s.hb)

theorem proper_scope_cover {C : Finset ι} (hC : C ∈ I.boundary.plan) (hne : C ≠ A) :
    C ⊆ A.erase s.a ∨ C ⊆ A.erase s.b := by
  rcases Finset.mem_union.mp (hC : C ∈ s.left ∪ s.right ∪ {A}) with hC | hC
  · exact (Finset.mem_union.mp hC).imp s.left_plan.subset_of_mem s.right_plan.subset_of_mem
  · exact (hne (Finset.mem_singleton.mp hC)).elim

theorem complete_proper {J : Finset ι × ℕ} (hJ : J ∈ Plan.gradedPlan I.boundary.plan)
    (hproper : J.1 ≠ A) : ∃ d, I.boundary.cell d = J :=
  (I.occupied_iff hJ).mpr (proper_scope_cover I (Plan.mem_gradedPlan.mp hJ).1 hproper)

theorem grade_le (d : Cell I.boundary) : I.boundary.grade d ≤ max nL nR := by
  rcases OrderedFaceBoundary.covered I.leftScheme I.rightScheme I.shared s.plan I.isPlan
      I.leftPlan_le I.rightPlan_le d with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · change (I.boundary.cell _).2 ≤ _; rw [OrderedFaceBoundary.left_index]
    have hd : I.left.scheme.grade d ≤ nL := by
      simpa using (I.left.scheme.grade_le_card_scope d).trans (Finset.card_le_univ _)
    exact hd.trans (le_max_left _ _)
  · change (I.boundary.cell _).2 ≤ _; rw [OrderedFaceBoundary.right_index]
    have hd : I.right.scheme.grade d ≤ nR := by
      simpa using (I.right.scheme.grade_le_card_scope d).trans (Finset.card_le_univ _)
    exact hd.trans (le_max_right _ _)

include I in
theorem card_left : (A.erase s.a).card = nL := by
  rw [← I.imageLeft, Finset.card_image_of_injective _ I.placeLeft.injective]; exact Finset.card_fin nL

include I in
theorem card_right : (A.erase s.b).card = nR := by
  rw [← I.imageRight, Finset.card_image_of_injective _ I.placeRight.injective]; exact Finset.card_fin nR

theorem left_visible : A.erase s.a ∈ I.boundary.plan :=
  Finset.mem_union_left _ (Finset.mem_union_left _ s.left_plan.domain_mem)

theorem right_visible : A.erase s.b ∈ I.boundary.plan :=
  Finset.mem_union_left _ (Finset.mem_union_right _ s.right_plan.domain_mem)

theorem intersection_visible : A.erase s.a ∩ A.erase s.b ∈ I.boundary.plan := by
  rw [AmalgamatedBoundaryPlan.erased_inter s]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ s.common_left)

theorem proper_lift {CI BJ : Finset ι × ℕ}
    (hCI : CI ∈ Plan.gradedPlan I.boundary.plan) (hBJ : BJ ∈ Plan.gradedPlan I.boundary.plan)
    (h : GradedLe CI BJ) (hne : CI ≠ BJ) (hB : BJ.1 ≠ A)
    (p : I.boundary.below CI → ExtOrd) (q : I.boundary.below BJ → ExtOrd) (γ : ExtOrd)
    (hp : RespectsSemanticsBelow I.rows CI p) (hq : RespectsSemanticsBelow I.rows BJ q)
    (hγ : extVisibilityReplace γ BJ.2 BJ.2 = γ)
    (ha : ∀ d, min (q (CellScheme.below.mono h d)) γ = min (p d) γ) :
    ∃ q', RespectsSemanticsBelow I.rows BJ q' ∧ (∀ d, min (q' d) γ = min (q d) γ) ∧
      ∀ d, q' (CellScheme.below.mono h d) = p d :=
  I.inherited_lift hCI hBJ h hne (proper_scope_cover I (Plan.mem_gradedPlan.mp hBJ).1 hB) p q γ hp hq hγ ha

end Input
end
end VaughtConjecture.Knight.SemSchemeBoundaryInput
