/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthHigherMixedExtension
public import VaughtConjecture.Knight.GrowthMixedGradeOne
public import VaughtConjecture.Knight.EffectiveGradeLifting

/-! # Bountifulness of the fixed full-height replicated growth carrier

The ledger uses the constructed mixed extension, restriction injectivity,
KVC's fixed-carrier original-face lifts, and the literal inherited faces.
Every target ambient is arbitrary and every actual auxiliary keeps its own cap.
Same-grade pairs exhaust the plan; the existing grade-change reduction supplies
all graded pairs. No bountifulness of an unfinished carrier is assumed.
-/

@[expose] public section

namespace VaughtConjecture.Knight.GrowthReplicatedBountiful
open AmalgamationPlan Transform Value ExtOrd CoatomBoundaryExtension Padded
open GrowthHigherMixed
noncomputable section
variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι}
  {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} (F : Source I) (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A)

section Cutoff
variable (t : ℕ) (ht : t + 2 ≤ A.card)
local notation "Rows" => rows F hA hB hC t ht

/-- Extend the actual mixed-target ambient, use the constructed original-face
lift at full scope, and restrict back. This includes source grade changes. -/
theorem original_to_mixed (hcov : F.Covered)
    {S V i j} (hS : (S, i) ∈ Plan.gradedPlan R)
    (hV : V ∈ R) (hmV : V = A ∨ ScopeReplicationCarrier.Mixed B C V)
    (hv : j ≤ V.card) (hjt : j ≤ t + 2)
    (h : GradedLe (S, i) (V, j)) (hs : S ⊆ B ∨ S ⊆ C) :
    CappedLift Rows h := by
  have hVA := I.isPlan.subset_of_mem hV
  obtain ⟨σ, hSσ, hσ⟩ := hcov hs
  intro p q γ hp hq hγ hag
  let hvA : GradedLe (V, j) (A, j) := ⟨hVA, le_rfl⟩
  obtain ⟨q', hq', hqeq⟩ := lawfulExtension F hA hB hC t ht
    V hV hmV j hv ((Plan.mem_gradedPlan.mp hS).2.1.trans_le h.2) hjt A hVA q hq
  obtain ⟨r, hr, hcap, hread⟩ := GrowthReplicatedRows.lift_to_full _ _ hs
      (Padded.build_subface F hA hB hC σ _ ht hS hSσ h.2 hjt) p q' γ hp hq' hγ (by grind [CellScheme.below.mono])
  refine ⟨fun d => r _, hr.mono hvA, ?_, by assumption⟩
  grind

/-- Every same-grade pair at an installed cutoff on one fixed carrier.
The strict arity hypothesis is used only for the donor-original direction. -/
theorem same_grade (hcov : F.Covered) (S V j)
    (hS : (S, j) ∈ Plan.gradedPlan R) (hV : (V, j) ∈ Plan.gradedPlan R)
    (hjt : j ≤ t + 2) (hSV : S ⊆ V) :
    CappedLift Rows (show GradedLe (S, j) (V, j) from ⟨hSV, le_rfl⟩) := by
  by_cases htarget : V ⊆ B ∨ V ⊆ C
  · obtain := hcov htarget
    grind [GrowthReplicatedRows.inherited_lift]
  have hmV : V = A ∨ ScopeReplicationCarrier.Mixed B C V := Or.inr
    ⟨by grind, by grind⟩
  by_cases hs : S ⊆ B ∨ S ⊆ C
  · exact original_to_mixed F hA hB hC t ht hcov hS
      (Plan.mem_gradedPlan.mp hV).1 hmV (Plan.mem_gradedPlan.mp hV).2.2 hjt _ hs
  exact cappedLift F hA hB hC t ht S (Plan.mem_gradedPlan.mp hS).1
    (Or.inr ⟨by grind, by grind⟩)
    j (Plan.mem_gradedPlan.mp hS).2.2 (Plan.mem_gradedPlan.mp hS).2.1 hjt
    V (Plan.mem_gradedPlan.mp hV).1 hmV (Plan.mem_gradedPlan.mp hV).2.2 hSV

end Cutoff

/-- The unchanged replicated growth rows are bountiful at full height.
Literal top, bottom caps, arbitrary lawful local ambients and all individual
auxiliary caps are included in the repository's `IsBountiful` conclusion. -/
theorem bountiful (h2 : 2 ≤ A.card) (hcov : F.Covered) :
    (rows F hA hB hC (A.card - 2) (by omega)).IsBountiful := by
  apply EffectiveGradeLifting.bountiful_of_same_grade
  intro S V j hS hV hSV
  have hp : (carrier F hA hB hC (A.card - 2) _).plan = R :=
    Padded.build_plan F hA hB hC _ (by omega)
  have hV' : (V, j) ∈ Plan.gradedPlan R := by grind
  have hj := (Plan.mem_gradedPlan.mp hV').2.2
  have hc := Finset.card_le_card (I.isPlan.subset_of_mem (Plan.mem_gradedPlan.mp hV').1)
  grind [same_grade]

end
end VaughtConjecture.Knight.GrowthReplicatedBountiful
