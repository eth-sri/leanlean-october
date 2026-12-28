/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.ScopeReplicationLifting
public import VaughtConjecture.Knight.PaddedNative

/-! # The actual growth rows on every mixed scope

Instantiate scope replication on the constructed one-scope growth layers.
The catalogue and the full padded grade-one base are unchanged. Every mixed
scope receives each eligible full-scope prototype, with actual enlarged rows.
Consistency, coding, selected lawfulness, prefix agreement and support are
derived. Original faces remain literal and ordered. Completeness through the
installed height no longer assumes that proper scopes lie in an original face.
This does not yet prove arbitrary mixed-section extension or bountifulness.
-/

@[expose] public section

namespace VaughtConjecture.Knight.GrowthReplicatedRows
open AmalgamationPlan Transform Value ExtOrd Padded ScopeReplicationCarrier
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι}
  {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} {F : Source I} {hA : 0 < A.card} {hB : B ⊂ A} {hC : C ⊂ A}
  {k : ℕ} (P : Layer F hA hB hC k)

/-- Every proper old owner lies inside an original face. This concerns
occupied cells, not a two-face cover of the whole plan. -/
theorem proper_covered (c) (hc : P.carrier.scope c ≠ A) :
    P.carrier.scope c ⊆ B ∨ P.carrier.scope c ⊆ C := by
  rcases P.cases c with ⟨d, rfl⟩ | ⟨hs, _, _⟩
  · rcases RelativeLadderLayer.cell_cases I.boundary hA d with
      ⟨e, rfl⟩ | ⟨v, rfl⟩
    · have hi := (P.base_index _).trans
        (RelativeLadderLayer.old_index I.boundary _ e)
      have he := (I.occupied_iff (I.boundary.cell_mem e)).mp (by grind)
      simp_all
    exact (hc ((congrArg Prod.fst (P.base_index _)).trans
      (by grind [RelativeLadderLayer.added_index]))).elim
  grind

abbrev carrier := ScopeReplicationCarrier.scheme P.carrier B C
abbrev old := ScopeReplicationCarrier.old P.carrier B C
abbrev erase := ScopeReplicationCarrier.erase P.carrier B C

def rows : Semantics (carrier P) :=
  ScopeReplicationSemantics.rows P.carrier B C (proper_covered P) P.rows

theorem consistent : (rows P).IsConsistent :=
  ScopeReplicationSemantics.consistent P.carrier B C _ P.rows P.consistent

theorem coded (hp : P.rows.IsCoded) : (rows P).IsCoded := by
  intro c d
  rw [← ScopeReplicationCarrier.erase_grade]
  aesop

def face {T} {E : CellScheme T} {semE : Semantics E}
    (F : ExactSemanticFace semE P.rows) (hT : T ⊆ B ∨ T ⊆ C) :
    ExactSemanticFace semE (rows P) :=
  ScopeReplicationSemantics.face P.carrier B C _ P.rows F hT

theorem copy_eq {V p}
    (hp : RespectsSemanticsBelow (rows P) V p) (a b)
    (hs : (carrier P).scope a.1 ⊆ (carrier P).scope b.1) (he : erase P a.1 = erase P b.1) :
    p a = p b :=
  ScopeReplicationSemantics.copy_eq P.carrier B C _ P.rows hp a b hs he

/-- Replication consumes the single-scope lift, not a selected rendering or
an assumed extension of the replicated ambient. -/
theorem lift_to_full {U j} (h : GradedLe U (A, j))
    (hside : U.1 ⊆ B ∨ U.1 ⊆ C) (hl : CoatomBoundaryExtension.CappedLift P.rows h) :
    CoatomBoundaryExtension.CappedLift (rows P) h :=
  ScopeReplicationLifting.lift_to_full P.carrier B C _ P.rows h hside hl

section Constructed
variable (F hA hB hC) (t : ℕ) (ht : t + 2 ≤ A.card)

abbrev built := build F hA hB hC (t + 1) ht

/-- A boundary face inside one of the two original faces, installed in the replicated layer. -/
def sideFace (f : Face I) (hf : f.D ⊆ B ∨ f.D ⊆ C) :
    ExactSemanticFace (PointImageSemantics.rows f.O.scheme f.place f.image f.O.rows)
      (rows (built F hA hB hC t ht)) := face _ (Layer.face _ f.face f.lt.not_ge) hf

theorem side_order (f hf) :
    StrictMono (sideFace F hA hB hC t ht f hf).map :=
  (old_order _ B C).comp ((Layer.original_order _).comp f.order)

/-- All actual plan scopes, mixed ones included, are occupied through the
installed height. No two-face coverage hypothesis remains. -/
theorem complete_through {V} (hV : V ∈ Plan.gradedPlan R)
    (hv : V.2 ≤ t + 2) :
    ∃ d, (carrier (built F hA hB hC t ht)).cell d = V := by
  classical
  let P := built F hA hB hC t ht
  by_cases hside : V.1 ⊆ B ∨ V.1 ⊆ C
  · obtain ⟨d, hd⟩ := (I.occupied_iff hV).mpr hside
    exact ⟨old P (P.baseMap (RelativeLadderLayer.old I.boundary _ d)), (old_index _ B C _).trans ((P.base_index _).trans
      (by grind [RelativeLadderLayer.old_index]))⟩
  obtain ⟨c, hc⟩ := Padded.build_occupied F hA hB hC _ ht
    V.2 (Plan.mem_gradedPlan.mp hV).2.1 hv
  have hg := congrArg Prod.snd hc
  change P.carrier.grade c = V.2 at hg
  refine ⟨atScope P.carrier B C V.1 (by
    rw [Padded.build_plan]; exact (Plan.mem_gradedPlan.mp hV).1) (Or.inr
    ⟨by grind, by grind⟩) c (by aesop)
    (hg ▸ (Plan.mem_gradedPlan.mp hV).2.2), ?_⟩
  grind [atScope_index]

end Constructed

/-- At full installed height every graded-plan index is occupied, including
all mixed scopes. This is completeness, not bountifulness. -/
theorem complete (h2 : 2 ≤ A.card) :
    (carrier (built F hA hB hC (A.card - 2) (by omega))).IsComplete := by
  intro V hV
  have hV' := by
    rwa [show (carrier _).plan = R from
      Padded.build_plan F hA hB hC ..] at hV
  have hg := (Plan.mem_gradedPlan.mp hV').2.2
  have hc := Finset.card_le_card (I.boundary.isPlan.subset_of_mem (Plan.mem_gradedPlan.mp hV').1)
  exact complete_through F hA hB hC _ _ hV' (by omega)

/-- Targets inside a literal original face use that face's existing
bountifulness, with no mixed-target extension premise. -/
theorem inherited_lift (t ht) (f : Face I) (hf : f.D ⊆ B ∨ f.D ⊆ C)
    {U V} (hU : U ∈ Plan.gradedPlan R) (hV : V ∈ Plan.gradedPlan R)
    (h : GradedLe U V) (hv : V.1 ⊆ f.D) :
    CoatomBoundaryExtension.CappedLift (rows (built F hA hB hC t ht)) h := by
  by_cases he : U = V
  · subst V; exact CoatomBoundaryExtension.lift_refl
  exact (sideFace F hA hB hC t ht f hf).lift hv (f.graded hU (h.1.trans hv)) (f.graded hV hv) h he
    (PointImageSemantics.bountiful _ _ _ _ f.O.complete f.O.bountiful)

end
end VaughtConjecture.Knight.GrowthReplicatedRows
