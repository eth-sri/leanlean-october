/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.NormalForm
public import VaughtConjecture.Knight.Reduction
public import VaughtConjecture.Knight.VisibilityAlgebra
public import VaughtConjecture.Knight.Domain
public import VaughtConjecture.Knight.CappedLifting
public import VaughtConjecture.Knight.FullScopeBountiful
public import VaughtConjecture.Knight.PartialSections

/-! # Exhaustive lifting reduction at the actual grade ceiling

Clamping a nominal grade loses no occurrence when all actual grades are
bounded. The original cap is retained, using visibility only downwards.
Same-scope grade changes then reduce the ledger to same-grade pairs.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.EffectiveGradeLifting
open Transform Value ExtOrd CoatomBoundaryExtension AmalgamationPlan

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
variable {sem : Semantics D} {K : ℕ} (hK : ∀ d : Cell D, D.grade d ≤ K)

/-- Every literal graded pair follows from same-grade pairs, without
completeness or a hypothesis about an already extended ambient. -/
theorem bountiful_of_same_grade
    (hsame : ∀ (C B i), (C, i) ∈ Plan.gradedPlan D.plan →
      (B, i) ∈ Plan.gradedPlan D.plan → (h : C ⊆ B) →
      CappedLift sem (show GradedLe (C, i) (B, i) from ⟨h, le_rfl⟩)) :
    sem.IsBountiful := by
  rintro ⟨C, i⟩ ⟨B, j⟩ hCI hBJ h _
  let hj : GradedLe (B, i) (B, j) := ⟨Finset.Subset.refl _, h.2⟩
  exact CappedLift.comp (hsame C B i hCI (Plan.mem_gradedPlan.mpr
    ⟨(Plan.mem_gradedPlan.mp hBJ).1, (Plan.mem_gradedPlan.mp hCI).2.1,
      h.2.trans (Plan.mem_gradedPlan.mp hBJ).2.2⟩) h.1)
    (bountiful_same_scope sem hj)

end VaughtConjecture.Knight.EffectiveGradeLifting
