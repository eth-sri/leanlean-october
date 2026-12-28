/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthReplicatedBountiful
public import VaughtConjecture.Knight.OrderedFaceRestriction
public import VaughtConjecture.Knight.ActualOccurrence
public import VaughtConjecture.Knight.TopSupportReceiving

/-! # The legal full-height replicated growth scheme

Coding, consistency and completeness of the installed rows compose with the
constructed all-grade bountifulness theorem. Both original inputs are literal
ordered semantic restrictions, including their rows and occurrence maps.
The generic ordered-face equality lemma is reused from `LowOnlyPaddedLegal`;
no LOW carrier or lifting theorem is used to supply growth bountifulness.

Stage-bounded selected displays and model receiving remain separate.
-/

@[expose] public section

namespace VaughtConjecture.Knight.GrowthReplicatedLegal
open Transform Value ExtOrd AmalgamationPlan Padded StageType
noncomputable section

theorem _root_.VaughtConjecture.Knight.StageType.eq_of_labels {α : Ordinal.{0}} {m : ℕ} {s t : S α m}
    {D : SemScheme m} (hs : s.scheme = D) (ht : t.scheme = D) (h : ∀ d,
      s.label (SemScheme.castCell hs.symm d) = t.label (SemScheme.castCell ht.symm d)) : s = t := by
  obtain ⟨_, l, _, _⟩ := s
  obtain ⟨_, l', _, _⟩ := t
  cases hs
  cases ht
  obtain rfl : l = l' := funext h
  rfl

variable {l m n J : ℕ} {B C : Finset (Fin l)} {R : Finset (Finset (Fin l))}
  {I : WholeDonorBoundary.Input Finset.univ B C R m n J} (F : Source I)
  (h2 : 2 ≤ (Finset.univ : Finset (Fin l)).card) (hB : B ⊂ Finset.univ) (hC : C ⊂ Finset.univ)
  (hcov : F.Covered)

/-- The actual full-height replicated carrier, with no assumed output lift. -/
def semScheme : SemScheme l where
  scheme := GrowthHigherMixed.carrier F (Nat.zero_lt_of_lt h2) hB hC
    ..
  rows := GrowthHigherMixed.rows F _ hB hC ..
  rows_coded := by grind [GrowthReplicatedRows.coded, Padded.build_coded]
  consistent := GrowthReplicatedRows.consistent _
  bountiful := by grind [GrowthReplicatedBountiful.bountiful]
  complete := GrowthReplicatedRows.complete h2

local notation "E" => semScheme F h2 hB hC hcov

theorem plan : (E).scheme.plan = R := Padded.build_plan F _ hB hC _ _

variable (f : Face I) (hf : f.D ⊆ B ∨ f.D ⊆ C)

def face : ExactSemanticFace (PointImageSemantics.rows f.O.scheme f.place f.image f.O.rows)
    (E).rows := GrowthReplicatedRows.sideFace F _ hB hC _ _ f hf

theorem face_plan : Plan.restrictPlan (E).scheme.plan f.D =
    f.O.scheme.plan.image (Finset.image f.place) := by rw [plan]; exact f.plan

theorem visible : Finset.univ.image f.place ∈ (E).scheme.plan :=
  OrderedFaceRestriction.visible f.O _ f.place f.image (by simp [face_plan])

include hf in
/-- Literal face equality, including its semantic rows and occurrence order. -/
theorem restrict : (E).restrictFace f.place (visible F h2 hB hC hcov f) = f.O :=
  OrderedFaceRestriction.restrict_eq f.O _ f.place f.image _
    (GrowthReplicatedRows.side_order F _ hB hC _ _ f hf) (by simp [face_plan])

theorem occurrence (d : Cell f.O.scheme) :
    CellScheme.restrictFace.toCell _ f.place (visible F h2 hB hC hcov f)
      (Fin.cast (congrArg (fun D : SemScheme f.s => D.scheme.card)
        (restrict F h2 hB hC hcov f hf)).symm d) = (face F h2 hB hC hcov f hf).map d :=
  OrderedFaceRestriction.toCell_eq f.O _ (E).rows f.place f.image
    _ (GrowthReplicatedRows.side_order F _ hB hC _ _ f hf)
    (by simp [face_plan]) d

/-- A type over the legal scheme restricts to each side, reading the literal occurrences. -/
theorem exists_restriction {α r} (hr : r.scheme = E) :
    ∃ s : S α f.s, typeMap f.place r = some s ∧ ∃ h : s.scheme = f.O, ∀ d,
      s.label (SemScheme.castCell h.symm d) =
        r.label (SemScheme.castCell hr.symm ((face F h2 hB hC hcov f hf).map d)) := by
  obtain := StageType.exists_restriction_with_map f.place
    _ (by grind [restrict]) _
    (occurrence F h2 hB hC hcov f hf) hr
  grind [StageType.label_mapCell]

theorem typeMap_side {α r} (hr : r.scheme = E) {s : S α f.s}
    (hs : s.scheme = f.O) (hl : ∀ d, s.label (SemScheme.castCell hs.symm d) =
      r.label (SemScheme.castCell hr.symm ((face F h2 hB hC hcov f hf).map d))) :
    typeMap f.place r = some s := by
  obtain ⟨s', hs', h, hl'⟩ := exists_restriction F h2 hB hC hcov f hf hr
  exact hs'.trans (congrArg some (eq_of_labels h hs (by grind)))

theorem index_le (d : Cell _) :
    GradedLe ((E).scheme.cell d) (Finset.univ, (Finset.univ : Finset (Fin l)).card) :=
  ⟨Finset.subset_univ _, ((E).scheme.grade_le_card_scope d).trans (Finset.card_le_univ _)⟩

/-- The occurrence of a layer cell in the legal scheme. -/
abbrev cell (d : Cell (Padded.build F (Nat.zero_lt_of_lt h2) hB hC
    _ (Nat.sub_add_cancel h2).le).carrier) :
    Cell (E).scheme := GrowthReplicatedRows.old _ d

/-- A lawful labelling of the top layer is a type over the legal scheme. -/
theorem exists_type {α} (hα : Order.IsSuccLimit α)
    {w}
    (hw : RespectsSemantics (Padded.build F _ hB hC ..).rows w) :
    ∃ r : S α l, ∃ hr : r.scheme = E,
      (∀ d, r.label (SemScheme.castCell hr.symm (cell F h2 hB hC hcov d)) = truncExt α (w d)) ∧
      ∀ d, ∃ e, r.label d = truncExt α (w e) := ⟨StageType.ofRespects hα E _ ((ScopeReplicationSemantics.duplicateBelow_respects _ _ _
    _ _ (fun d => ⟨Finset.subset_univ _, (CellScheme.grade_le_card_scope ..).trans (Finset.card_le_univ _)⟩) (hw.toBelow (Finset.univ,
      Finset.univ.card))).toRespects (index_le F h2 hB hC hcov)), rfl,
    fun d => congrArg (truncExt α ∘ w) (ScopeReplicationCarrier.erase_old _ _ _ d),
    by aesop⟩

end
end VaughtConjecture.Knight.GrowthReplicatedLegal
