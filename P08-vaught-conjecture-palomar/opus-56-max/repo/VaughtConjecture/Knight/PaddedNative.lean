/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PaddedInstall

/-! # Native rows of padded layers and provenance of their higher owners

Every higher full owner of an iterated layer is the inherited copy of a native ceiling leaf; its
row reads the base ladder through the leaf's own canonical source. -/

@[expose] public section

namespace VaughtConjecture.Knight.Padded
open Transform Value ExtOrd
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} (F : Source I) (hA : 0 < A.card) (hB : B ⊂ A)
  (hC : C ⊂ A) (t : ℕ) (ht : t + 2 ≤ A.card)

abbrev owner (a : F.Anchor (t + 2)) : Cell (build F hA hB hC _ ht).carrier :=
  ((build F hA hB hC t _).controller ht a).1

abbrev source (a : F.Anchor (t + 2)) : Cell (build F hA hB hC _ ht).carrier → ExtOrd :=
  (build F hA hB hC t _).source t.succ_pos ht a

/-- The base rank anchor of a native source. -/
def anchor (a : F.Anchor (t + 2)) : F.Anchor 1 :=
  (build F hA hB hC t (Nat.le_of_succ_le ht)).birth (t + 1).le_succ a.1 a.2.2 a.ne_top

abbrev ceiling (t : ℕ) : ExtOrd := CanonicalFieldLayer.ceiling (t + 2) F.Field

theorem owner_index (a) :
    (build F hA hB hC _ ht).carrier.cell (owner F hA hB hC t ht a) = (A, t + 2) :=
  (Layer.controller _ _ a).2

theorem owner_row (a d) :
    (build F hA hB hC _ ht).rows.E (owner F hA hB hC t ht a) d =
      source F hA hB hC t ht a d.1 := ScopedSourcePrefixLayer.Data.row_new _ _ d

theorem anchor_ranks (a f) :
    RelativeLadderLayer.ranks (F.fields 1) (anchor F hA hB hC t ht a) f =
      LadderScalarRendering.fieldRank a.1 f := Layer.birth_ranks _ _ _ _ _ f

theorem source_base (a d) :
    source F hA hB hC t ht a ((build F hA hB hC _ ht).baseMap d) =
      RelativeLadderLayer.renderWith I.boundary hA F.field (F.fields 1)
        (anchor F hA hB hC t ht a) a.1 (ceiling F t) d := Layer.source_base _ _ _ a d

theorem source_diagonal (a) :
    source F hA hB hC t ht a (owner F hA hB hC t ht a) = ceiling F t :=
  ScopedSourcePrefixLayer.Data.profile_diagonal ..

theorem source_original (a d) :
    source F hA hB hC t ht a ((build F hA hB hC _ ht).baseMap
      (RelativeLadderLayer.old I.boundary hA d)) = a.1 (F.field d) :=
  Layer.source_original _ _ _ a d

abbrev ladder (v) :=
  (build F hA hB hC _ ht).baseMap (RelativeLadderLayer.added I.boundary hA v)

theorem ladder_index (v) :
    (build F hA hB hC _ ht).carrier.cell (ladder F hA hB hC t ht v) = (A, 1) := by
  grind [Layer.base_index, RelativeLadderLayer.added_index]

theorem source_ladder (a v) :
    source F hA hB hC t ht a (ladder F hA hB hC t ht v) =
      SupportLadderRows.image (RelativeLadderLayer.ranks (F.fields 1)) (anchor F hA hB hC t ht a)
        (LadderScalarRendering.level (LadderScalarRendering.values a.1) (ceiling F t)) v := by
  rw [ladder, source_base]
  exact congrArg _ (RelativeLadderLayer.rankIndex_added _ _ _ _ _ v)

theorem source_shadow_sup (a f) :
    Finset.univ.sup (fun b => source F hA hB hC t ht a
      (ladder F hA hB hC t ht (SupportLadderRows.shadow b f))) = a.1 f := by
  classical
  have he := SupportLadderRows.readout_image
    (fun b f => le_of_lt (RelativeLadderLayer.rank_bound (F.fields 1) b f))
    (anchor F hA hB hC t ht a)
    (LadderScalarRendering.level_mono (LadderScalarRendering.values_bound a.bound)) f
  grind [SupportLadderRows.readout, source_ladder, anchor_ranks, LadderScalarRendering.field_readback]

theorem source_spare (a) :
    source F hA hB hC t ht a (ladder F hA hB hC t ht
      (SupportLadderRows.leaf (by exact Nat.succ_pos _) (anchor F hA hB hC t ht a))) =
        ceiling F t := by
  rw [source_ladder, SupportLadderRows.image]
  have he := SupportLadderRows.index_leaf (profile := RelativeLadderLayer.ranks (F.fields 1))
    (show 0 < RelativeLadderLayer.rungs (X := F.Field) from Nat.succ_pos _)
    (anchor F hA hB hC t ht a) (anchor F hA hB hC t ht a)
  rw [FiniteProfileControllers.cut_refl] at he
  exact (congrArg _ he).trans
    (ite_eq_left (Nat.lt_succ_of_le (LadderScalarRendering.values_card_le a.1)))

theorem source_ceiling_at (a i) (hi : 1 ≤ i) (hit : i ≤ t + 2) :
    ∃ c : Cell _,
      (build F hA hB hC _ ht).carrier.cell c = (A, i) ∧
        source F hA hB hC t ht a c = ceiling F t := by
  rcases hit.eq_or_lt with rfl | h
  · grind [owner_index, source_diagonal]
  obtain ⟨c, hc, hv⟩ := (build F hA hB hC t _).ceiling_at _ a.1 a.2.2 a.ne_top
    (Layer.grid_mono (X := F.Field)) (by grind [Layer.ceiling_mono]) a.bound i hi
    (Nat.le_of_lt_succ h)
  exact ⟨Layer.old _ _ c, (SourceLayerCarrier.cell_toCell ..).trans hc,
    (Layer.source_old _ _ _ a c).trans hv⟩

/-- Constructed birth data for an actual owner on a fixed final carrier. -/
structure Origin (c) where
  birth : ℕ
  birth_le : birth ≤ t
  height : birth + 2 ≤ A.card
  member : F.Anchor _
  map : Cell (build F hA hB hC _ height).carrier →
    Cell (build F hA hB hC _ ht).carrier
  order : StrictMono map
  index : ∀ d, (build F hA hB hC _ ht).carrier.cell (map d) =
    (build F hA hB hC _ height).carrier.cell d
  base : ∀ d, map ((build F hA hB hC _ height).baseMap d) =
    (build F hA hB hC _ ht).baseMap d
  occurrence : map (owner F hA hB hC birth height member) = c
  domain : (build F hA hB hC _ height).carrier.below
      ((build F hA hB hC _ height).carrier.cell
        (owner F hA hB hC birth height member)) ≃
    (build F hA hB hC _ ht).carrier.below _
  domain_val : ∀ d, (domain d).1 = map d.1
  row : ∀ d, (build F hA hB hC _ ht).rows.E c (domain d) =
    source F hA hB hC birth height member d.1

/-- Exhaustive actual-owner provenance, including every inherited layer. -/
theorem exists_origin (c)
    (hc : (build F hA hB hC _ ht).carrier.scope c = A)
    (hg : 2 ≤ (build F hA hB hC _ ht).carrier.grade c) :
    Nonempty (Origin F hA hB hC t ht c) := by
  induction t with
  | zero | succ t ih =>
    obtain ⟨x, rfl⟩ := (SourceLayerCarrier.enumeration _ _ _ (Nat.succ_pos _) ht).surjective c
    rcases x with d | a
    · have hs :=
        (congrArg Prod.fst (SourceLayerCarrier.cell_toCell ..)).symm.trans hc
      have hd :=
        hg.trans_eq (congrArg Prod.snd (SourceLayerCarrier.cell_toCell ..))
      first
      | exact absurd ((base_full_grade F hA hB hC d hs).symm.trans_ge hd) (by decide)
      | obtain ⟨O⟩ := ih _ d hs hd
        exact ⟨⟨O.birth, O.birth_le.trans t.le_succ, O.height, O.member, fun d => Layer.old _ ht _,
          (SourceLayerCarrier.old_order ..).comp O.order,
          fun d => (SourceLayerCarrier.cell_toCell ..).trans (O.index d),
          fun d => congrArg _ (O.base d), congrArg _ O.occurrence,
          O.domain.trans (Layer.ownerEquiv _ (Nat.succ_pos _) ht d),
          fun d => congrArg (Layer.old _ _) (O.domain_val d),
          fun e => (Layer.inherited_row _ _ _ d _).trans (O.row e)⟩⟩
    exact ⟨⟨_, le_rfl, ht, a, id, strictMono_id, by simp, by simp, rfl, .refl _,
      fun _ => rfl, owner_row F hA hB hC _ ht a⟩⟩

/-- Canonical chosen provenance, constructed from the actual inventory. -/
def origin (c) (hc : (build F hA hB hC _ ht).carrier.scope c = A)
    (hg : 2 ≤ (build F hA hB hC _ ht).carrier.grade c) : Origin F hA hB hC t ht c :=
  Classical.choice (exists_origin F hA hB hC t ht c hc hg)

namespace Origin
variable {F hA hB hC t ht} {c : Cell (build F hA hB hC (t + 1) ht).carrier}
  (O : Origin F hA hB hC t ht c)

theorem owner_index : (build F hA hB hC _ ht).carrier.cell c = (A, O.birth + 2) :=
  (congrArg _ O.occurrence).symm.trans
    ((O.index _).trans (by grind [Padded.owner_index]))

/-- The row of an owner at the image of a native argument. -/
theorem row_map (d) (hd : GradedLe ((build F hA hB hC _ O.height).carrier.cell d)
      ((build F hA hB hC _ O.height).carrier.cell
        (owner F hA hB hC O.birth O.height O.member)))
    (h) :
    (build F hA hB hC _ ht).rows.E c ⟨O.map d, h⟩ =
      source F hA hB hC O.birth O.height O.member d :=
  (congrArg _ (Subtype.ext (O.domain_val ⟨d, hd⟩).symm)).trans (O.row _)

theorem row_diagonal :
    (build F hA hB hC _ ht).rows.E c ⟨c, GradedLe.refl _⟩ = ceiling F O.birth := (congrArg _ (Subtype.ext O.occurrence.symm)).trans
    ((O.row_map _ (GradedLe.refl _) (by simp [O.occurrence, GradedLe.refl])).trans (by simp [source_diagonal]))

/-- An actual base occurrence in this inherited owner's domain. -/
def baseArgument (d : Cell _)
    (hd : GradedLe ((Padded.base F hA).cell d) (A, O.birth + 2)) :
    (build F hA hB hC _ ht).carrier.below ((build F hA hB hC _ ht).carrier.cell c) :=
  ⟨(build F hA hB hC _ ht).baseMap d, by rwa [Layer.base_index, O.owner_index]⟩

theorem row_base_source (d hd) :
    (build F hA hB hC _ ht).rows.E c (O.baseArgument d hd) =
      source F hA hB hC O.birth O.height O.member
        ((build F hA hB hC _ O.height).baseMap d) :=
  (congrArg _ (Subtype.ext (O.base d).symm)).trans (O.row_map _
    (by grind [Layer.base_index, Padded.owner_index])
    (by rw [O.base]; exact (O.baseArgument d hd).2))

theorem row_original (d hd) :
    (build F hA hB hC _ ht).rows.E c
      (O.baseArgument (RelativeLadderLayer.old I.boundary hA d)
        (by simpa only [RelativeLadderLayer.old_index] using hd)) = O.member.1 (F.field d) := by
  rw [row_base_source, source_original]

def ladderArgument (v : RelativeLadderLayer.Point (X := F.Field) (Q := F.Anchor 1)) :
    (build F hA hB hC _ ht).carrier.below ((build F hA hB hC _ ht).carrier.cell c) :=
  O.baseArgument (RelativeLadderLayer.added I.boundary hA v)
    (by rw [RelativeLadderLayer.added_index]; exact ⟨le_rfl, Nat.succ_pos _⟩)

theorem row_ladder_source (v) :
    (build F hA hB hC _ ht).rows.E c (O.ladderArgument v) =
      source F hA hB hC O.birth O.height O.member (ladder F hA hB hC O.birth O.height v) :=
  O.row_base_source ..

/-- The full rank table, not merely represented-field readouts. -/
theorem row_ladder (v) :
    (build F hA hB hC _ ht).rows.E c (O.ladderArgument v) =
      SupportLadderRows.image (RelativeLadderLayer.ranks (F.fields 1))
        (anchor F hA hB hC O.birth O.height O.member)
        (LadderScalarRendering.level (LadderScalarRendering.values O.member.1)
          (ceiling F O.birth)) v := by
  rw [O.row_ladder_source, source_ladder]

theorem row_shadow_sup (f) :
    Finset.univ.sup (fun b => (build F hA hB hC _ ht).rows.E c
      (O.ladderArgument (SupportLadderRows.shadow b f))) = O.member.1 f := by
  simp [O.row_ladder_source]
  simp [source_shadow_sup]

theorem row_spare : (build F hA hB hC _ ht).rows.E c
    (O.ladderArgument (SupportLadderRows.leaf (by exact Nat.succ_pos _)
      (anchor F hA hB hC O.birth O.height O.member))) = ceiling F O.birth :=
  (O.row_ladder_source _).trans (by simp [source_spare])

theorem row_ceiling_at (i) (hi : 1 ≤ i) (hib : i ≤ O.birth + 2) :
    ∃ d : (build F hA hB hC _ ht).carrier.below
        _,
      (build F hA hB hC _ ht).carrier.cell d.1 = (A, i) ∧
        (build F hA hB hC _ ht).rows.E c d = ceiling F O.birth := by
  obtain ⟨d, hd, hv⟩ := source_ceiling_at F hA hB hC O.birth O.height O.member i hi hib
  have h := (O.index d).trans hd
  exact ⟨⟨O.map d, by rw [h, O.owner_index]; exact ⟨le_rfl, hib⟩⟩, h,
    (O.row_map d (by rw [hd, Padded.owner_index]; exact ⟨le_rfl, hib⟩) _).trans hv⟩

end Origin

end
end VaughtConjecture.Knight.Padded
