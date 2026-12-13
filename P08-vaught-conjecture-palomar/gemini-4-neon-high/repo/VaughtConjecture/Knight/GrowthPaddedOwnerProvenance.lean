/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthPaddedTower

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd Growth GrowthOrderedBase GrowthHigherSources GrowthPaddedTower

noncomputable section

namespace GrowthPaddedNativeRows

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
  (T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft I.commonRight I.visibleRight I.faceRight X)
  (hA : 2 ≤ A.card) (hB : B ⊂ A) (hC : C ⊂ A)

def owner : (t : ℕ) → (ht : t + 2 ≤ A.card) → Catalogue X (t + 2) → Cell (build I X T hA hB hC t ht).carrier
  | 0, _, a => GrowthPaddedSuccessor.leaf I X T hA hB hC a
  | t + 1, _, a => (PaddedLadder.Layer.stepController (build I X T hA hB hC t (by omega)) (by omega) a).1

def source : (t : ℕ) → (ht : t + 2 ≤ A.card) → Catalogue X (t + 2) → Cell (build I X T hA hB hC t ht).carrier → ExtOrd
  | 0, _, a => GrowthPaddedSuccessor.source I X T hA hB hC a
  | t + 1, _, a => PaddedLadder.Layer.stepSource (build I X T hA hB hC t (by omega)) (by omega) (by omega) a

def anchor : (t : ℕ) → (ht : t + 2 ≤ A.card) → Catalogue X (t + 2) → Catalogue X 1
  | 0, _, a => GrowthPaddedSuccessor.baseAnchor X a
  | t + 1, _, a => PaddedLifts.stepSourceBirth (build I X T hA hB hC t (by omega)) a

def ceiling (t : ℕ) : ExtOrd := CanonicalFieldLayer.ceiling (t + 2) (Field I.right.scheme I.left.scheme)

theorem owner_index (t : ℕ) (ht : t + 2 ≤ A.card) (a : Catalogue X (t + 2)) :
    (build I X T hA hB hC t ht).carrier.cell (owner I X T hA hB hC t ht a) = (A, t + 2) := by
  cases t with
  | zero => exact GrowthPaddedSuccessor.leaf_index I X T hA hB hC a
  | succ t => exact (PaddedLadder.Layer.stepController (build I X T hA hB hC t (by omega)) (by omega) a).2

theorem owner_row (t : ℕ) (ht : t + 2 ≤ A.card) (a : Catalogue X (t + 2))
    (d : (build I X T hA hB hC t ht).carrier.below ((build I X T hA hB hC t ht).carrier.cell (owner I X T hA hB hC t ht a))) :
    (build I X T hA hB hC t ht).rows.E (owner I X T hA hB hC t ht a) d = source I X T hA hB hC t ht a d.1 := by
  cases t with
  | zero => exact GrowthPaddedSuccessor.leaf_row I X T hA hB hC a d
  | succ t => exact SourcePrefixLayer.Data.row_new _ _ d

theorem anchor_ranks (t : ℕ) (ht : t + 2 ≤ A.card) (a : Catalogue X (t + 2)) (f : Field I.right.scheme I.left.scheme) :
    RelativeLadderLayer.ranks (fields X 1) (anchor I X T hA hB hC t ht a) f = LadderScalarRendering.fieldRank (fields X (t + 2) a) f := by
  cases t with
  | zero => exact GrowthPaddedSuccessor.baseAnchor_ranks X a f
  | succ t => exact PaddedLifts.stepSourceBirth_ranks (build I X T hA hB hC t (by omega)) a f

theorem source_base (t : ℕ) (ht : t + 2 ≤ A.card) (a : Catalogue X (t + 2)) (d : Cell (base I X T hA hB hC)) :
    source I X T hA hB hC t ht a ((build I X T hA hB hC t ht).baseMap d) =
      RelativeLadderLayer.renderWith I.boundary (by omega : 0 < A.card) (field I) (fields X 1)
        (anchor I X T hA hB hC t ht a) (fields X (t + 2) a) (ceiling I t) d := by
  cases t with
  | zero => exact LadderWeightedSuccessor.Input.source_old _ a d
  | succ t => exact PaddedLifts.stepSource_base (build I X T hA hB hC t (by omega)) (by omega) ht a d

theorem source_diagonal (t : ℕ) (ht : t + 2 ≤ A.card) (a : Catalogue X (t + 2)) :
    source I X T hA hB hC t ht a (owner I X T hA hB hC t ht a) = ceiling I t := by
  cases t with
  | zero => exact GrowthPaddedSuccessor.source_ceiling I X T hA hB hC a
  | succ t => exact SourcePrefixLayer.Data.profile_diagonal _ _

abbrev ladder (t : ℕ) (ht : t + 2 ≤ A.card) (v : RelativeLadderLayer.Point (X := Field I.right.scheme I.left.scheme) (Q := Catalogue X 1)) :=
  (build I X T hA hB hC t ht).baseMap (RelativeLadderLayer.added I.boundary (by omega : 0 < A.card) v)

theorem ladder_index (t : ℕ) (ht : t + 2 ≤ A.card) (v : RelativeLadderLayer.Point (X := Field I.right.scheme I.left.scheme) (Q := Catalogue X 1)) :
    (build I X T hA hB hC t ht).carrier.cell (ladder I X T hA hB hC t ht v) = (A, 1) := by
  rw [ladder, PaddedLadder.Layer.base_index, RelativeLadderLayer.added_index]

theorem source_ladder (t : ℕ) (ht : t + 2 ≤ A.card) (a : Catalogue X (t + 2))
    (v : RelativeLadderLayer.Point (X := Field I.right.scheme I.left.scheme) (Q := Catalogue X 1)) :
    source I X T hA hB hC t ht a (ladder I X T hA hB hC t ht v) =
      SupportLadderRows.image (RelativeLadderLayer.ranks (fields X 1)) (anchor I X T hA hB hC t ht a)
        (LadderScalarRendering.level (LadderScalarRendering.values (fields X (t + 2) a)) (ceiling I t)) v := by
  rw [ladder, source_base]; change RelativeLadderLayer.image _ _ _ _ _ _ (RelativeLadderLayer.added _ _ v) = _
  rw [RelativeLadderLayer.image, RelativeLadderLayer.rankIndex_added]; rfl

theorem source_shadow_sup (t : ℕ) (ht : t + 2 ≤ A.card) (a : Catalogue X (t + 2)) (f : Field I.right.scheme I.left.scheme) :
    (Finset.univ : Finset (Catalogue X 1)).sup (fun b => source I X T hA hB hC t ht a (ladder I X T hA hB hC t ht (SupportLadderRows.shadow b f))) =
      fields X (t + 2) a f := by
  classical
  have he := SupportLadderRows.readout_image (H := RelativeLadderLayer.rungs (X := Field I.right.scheme I.left.scheme))
    (fun b f => le_of_lt (RelativeLadderLayer.rank_bound (fields X 1) b f)) (anchor I X T hA hB hC t ht a)
    (LadderScalarRendering.level_mono (LadderScalarRendering.values_bound (anchor_bound X a))) f
  simp only [SupportLadderRows.readout] at he
  rw [show Fintype.ofFinite (Catalogue X 1) = (inferInstance : Fintype (Catalogue X 1)) from Subsingleton.elim _ _] at he
  simp only [source_ladder]; unfold ceiling; rw [he, anchor_ranks, LadderScalarRendering.field_readback]

theorem source_spare (t : ℕ) (ht : t + 2 ≤ A.card) (a : Catalogue X (t + 2)) :
    source I X T hA hB hC t ht a (ladder I X T hA hB hC t ht (SupportLadderRows.leaf (Nat.succ_pos _) (anchor I X T hA hB hC t ht a))) =
      ceiling I t := by
  rw [source_ladder, SupportLadderRows.image]
  have he := SupportLadderRows.index_leaf (profile := RelativeLadderLayer.ranks (fields X 1))
    (show 0 < RelativeLadderLayer.rungs (X := Field I.right.scheme I.left.scheme) from Nat.succ_pos _)
    (anchor I X T hA hB hC t ht a) (anchor I X T hA hB hC t ht a)
  rw [FiniteProfileControllers.cut_refl] at he
  exact (congrArg _ he).trans (by rw [LadderScalarRendering.level]; exact ite_eq_left ((LadderScalarRendering.values_card_le _).trans_lt (Nat.lt_succ_self _)))

theorem source_ceiling_at (t : ℕ) (ht : t + 2 ≤ A.card) (a : Catalogue X (t + 2)) (i : ℕ) (hi : 1 ≤ i) (hit : i ≤ t + 2) :
    ∃ c : Cell (build I X T hA hB hC t ht).carrier, (build I X T hA hB hC t ht).carrier.cell c = (A, i) ∧
      source I X T hA hB hC t ht a c = ceiling I t := by
  by_cases he : i = t + 2
  · subst i; exact ⟨_, owner_index I X T hA hB hC t ht a, source_diagonal I X T hA hB hC t ht a⟩
  cases t with
  | zero =>
    have : i = 1 := by omega
    subst i; exact ⟨_, ladder_index I X T hA hB hC 0 ht _, source_spare I X T hA hB hC 0 ht a⟩
  | succ t =>
    let P := build I X T hA hB hC t (by omega)
    obtain ⟨c, hc, hv⟩ := P.ceiling_at (Nat.le_succ (t + 2)) (state X a) (state_admitted X a) (state_proper X a)
      (G := PaddedLadder.Layer.stepGrid P) (H := PaddedLadder.Layer.stepCeiling P)
      (fun _ hz => (PairedSlotComparison.sourceGrid_visible hz).mono (Nat.le_succ _))
      ((PairedSlotComparison.sourceGrid_visible (PairedSlotComparison.sourceGrid_endpoint le_rfl)).mono (Nat.le_succ _))
      (fun f => by change (state X a).profile f ≤ _; rw [state_profile]; exact anchor_bound X a f) i hi (by omega)
    exact ⟨PaddedLadder.Layer.stepOld P (by omega) c, (SourceLayerCarrier.cell_toCell _ _ _ _ _ _).trans hc,
      (P.stepSource_old (by omega) (by omega) a c).trans hv⟩

end GrowthPaddedNativeRows

namespace GrowthPaddedOwnerProvenance
open GrowthPaddedNativeRows

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  (I : WholeDonorBoundary.Input A B C R m (n + 1) J)
  (X : RelativeData I.right.scheme I.right.rows I.left.scheme I.left.rows)
  (T : RootAttachment I.common I.commonLeft I.visibleLeft I.faceLeft I.commonRight I.visibleRight I.faceRight X)
  (hA : 2 ≤ A.card) (hB : B ⊂ A) (hC : C ⊂ A)

structure Origin (t : ℕ) (ht : t + 2 ≤ A.card) (c : Cell (build I X T hA hB hC t ht).carrier) where
  birth : ℕ
  birth_le : birth ≤ t
  height : birth + 2 ≤ A.card
  member : Catalogue X (birth + 2)
  map : Cell (build I X T hA hB hC birth height).carrier → Cell (build I X T hA hB hC t ht).carrier
  index : ∀ d, (build I X T hA hB hC t ht).carrier.cell (map d) = (build I X T hA hB hC birth height).carrier.cell d
  base : ∀ d, map ((build I X T hA hB hC birth height).baseMap d) = (build I X T hA hB hC t ht).baseMap d
  occurrence : map (owner I X T hA hB hC birth height member) = c
  domain : (build I X T hA hB hC birth height).carrier.below ((build I X T hA hB hC birth height).carrier.cell (owner I X T hA hB hC birth height member)) ≃
    (build I X T hA hB hC t ht).carrier.below ((build I X T hA hB hC t ht).carrier.cell c)
  domain_val : ∀ d, (domain d).1 = map d.1
  row : ∀ d, (build I X T hA hB hC t ht).rows.E c (domain d) = source I X T hA hB hC birth height member d.1

theorem exists_origin (t : ℕ) (ht : t + 2 ≤ A.card) (c : Cell (build I X T hA hB hC t ht).carrier)
    (hc : (build I X T hA hB hC t ht).carrier.scope c = A) (hg : 2 ≤ (build I X T hA hB hC t ht).carrier.grade c) :
    Nonempty (Origin I X T hA hB hC t ht c) := by
  induction t with
  | zero =>
    rcases GrowthPaddedSuccessor.cell_cases I X T hA hB hC c with ⟨d, rfl⟩ | ⟨a, rfl⟩
    · have hi : (build I X T hA hB hC 0 ht).carrier.cell (GrowthPaddedSuccessor.old I X T hA hB hC d) = (base I X T hA hB hC).cell d :=
        SourceLayerCarrier.cell_toCell _ _ _ _ _ _
      have he : (base I X T hA hB hC).grade d = 1 := base_full_grade I X T hA hB hC d ((congrArg Prod.fst hi).symm.trans hc)
      have hh : 2 ≤ (base I X T hA hB hC).grade d := hg.trans_eq (congrArg Prod.snd hi); omega
    · exact ⟨⟨0, le_rfl, ht, a, id, fun _ => rfl, fun _ => rfl, rfl, Equiv.refl _, fun _ => rfl, owner_row I X T hA hB hC 0 ht a⟩⟩
  | succ t ih =>
    let P := build I X T hA hB hC t (by omega)
    obtain ⟨x, hx⟩ := (SourceLayerCarrier.enumeration P.carrier (Catalogue X (t + 2 + 1)) (t + 2 + 1) (Nat.succ_pos _) (by omega)).surjective c
    change SourceLayerCarrier.toCell _ _ _ _ _ x = c at hx
    rcases x with d | a
    · rw [← hx] at hc hg ⊢
      have hi : (build I X T hA hB hC (t + 1) ht).carrier.cell (SourceLayerCarrier.toCell P.carrier (Catalogue X (t + 2 + 1)) (t + 2 + 1) (Nat.succ_pos _) (by omega) (.inl d)) = P.carrier.cell d :=
        SourceLayerCarrier.cell_toCell _ _ _ _ _ _
      obtain ⟨O⟩ := ih (by omega) d ((congrArg Prod.fst hi).symm.trans hc) (hg.trans_eq (congrArg Prod.snd hi))
      exact ⟨⟨O.birth, O.birth_le.trans (Nat.le_succ t), O.height, O.member,
        fun e => PaddedLadder.Layer.stepOld P (by omega) (O.map e),
        fun e => (SourceLayerCarrier.cell_toCell _ _ _ _ _ _).trans (O.index e),
        fun e => congrArg (PaddedLadder.Layer.stepOld _ _) (O.base e),
        congrArg (PaddedLadder.Layer.stepOld _ _) O.occurrence,
        O.domain.trans (PaddedLadder.Layer.stepOwnerEquiv P (by omega) (by omega) d),
        fun e => congrArg (PaddedLadder.Layer.stepOld _ _) (O.domain_val e),
        fun e => (PaddedLadder.Layer.stepInherited_row P (by omega) (by omega) d (O.domain e)).trans (O.row e)⟩⟩
    · rw [← hx]
      exact ⟨⟨t + 1, le_rfl, ht, a, id, fun _ => rfl, fun _ => rfl, rfl, Equiv.refl _, fun _ => rfl, owner_row I X T hA hB hC (t + 1) ht a⟩⟩

def origin (t : ℕ) (ht : t + 2 ≤ A.card) (c : Cell (build I X T hA hB hC t ht).carrier)
    (hc : (build I X T hA hB hC t ht).carrier.scope c = A) (hg : 2 ≤ (build I X T hA hB hC t ht).carrier.grade c) :
    Origin I X T hA hB hC t ht c :=
  Classical.choice (exists_origin I X T hA hB hC t ht c hc hg)

namespace Origin
variable {I X T hA hB hC} {t : ℕ} {ht : t + 2 ≤ A.card} {c : Cell (build I X T hA hB hC t ht).carrier}
  (O : Origin I X T hA hB hC t ht c)

theorem owner_index : (build I X T hA hB hC t ht).carrier.cell c = (A, O.birth + 2) :=
  (congrArg _ O.occurrence).symm.trans ((O.index _).trans (GrowthPaddedNativeRows.owner_index I X T hA hB hC O.birth O.height O.member))

theorem row_diagonal : (build I X T hA hB hC t ht).rows.E c ⟨c, GradedLe.refl _⟩ = ceiling I O.birth := by
  let e : (build I X T hA hB hC O.birth O.height).carrier.below
      ((build I X T hA hB hC O.birth O.height).carrier.cell (owner I X T hA hB hC O.birth O.height O.member)) := ⟨_, GradedLe.refl _⟩
  exact (congrArg ((build I X T hA hB hC t ht).rows.E c) (Subtype.ext ((O.domain_val e).trans O.occurrence))).symm.trans
    ((O.row e).trans (source_diagonal I X T hA hB hC O.birth O.height O.member))

def baseArgument (d : Cell (GrowthPaddedTower.base I X T hA hB hC)) (hd : GradedLe ((GrowthPaddedTower.base I X T hA hB hC).cell d) (A, O.birth + 2)) :
    (build I X T hA hB hC t ht).carrier.below ((build I X T hA hB hC t ht).carrier.cell c) :=
  ⟨(build I X T hA hB hC t ht).baseMap d, by rw [PaddedLadder.Layer.base_index, O.owner_index]; exact hd⟩

theorem row_base_source (d : Cell (GrowthPaddedTower.base I X T hA hB hC)) (hd : GradedLe ((GrowthPaddedTower.base I X T hA hB hC).cell d) (A, O.birth + 2)) :
    (build I X T hA hB hC t ht).rows.E c (O.baseArgument d hd) =
      source I X T hA hB hC O.birth O.height O.member ((build I X T hA hB hC O.birth O.height).baseMap d) := by
  let e : (build I X T hA hB hC O.birth O.height).carrier.below
      ((build I X T hA hB hC O.birth O.height).carrier.cell (owner I X T hA hB hC O.birth O.height O.member)) :=
    ⟨(build I X T hA hB hC O.birth O.height).baseMap d, by rw [PaddedLadder.Layer.base_index, GrowthPaddedNativeRows.owner_index]; exact hd⟩
  rw [← show O.domain e = O.baseArgument d hd from Subtype.ext ((O.domain_val e).trans (O.base d)), O.row]

theorem row_original (d : Cell I.boundary) (hd : GradedLe (I.boundary.cell d) (A, O.birth + 2)) :
    (build I X T hA hB hC t ht).rows.E c
      (O.baseArgument (RelativeLadderLayer.old I.boundary (by omega : 0 < A.card) d) (by simpa only [RelativeLadderLayer.old_index] using hd)) =
      fields X (O.birth + 2) O.member (field I d) := by
  rw [row_base_source, source_base]
  exact RelativeLadderLayer.renderWith_old _ _ _ _ _ _ _ (anchor_ranks I X T hA hB hC O.birth O.height O.member) d

def ladderArgument (v : RelativeLadderLayer.Point (X := Field I.right.scheme I.left.scheme) (Q := Catalogue X 1)) :
    (build I X T hA hB hC t ht).carrier.below ((build I X T hA hB hC t ht).carrier.cell c) :=
  O.baseArgument (RelativeLadderLayer.added I.boundary (by omega : 0 < A.card) v) (by rw [RelativeLadderLayer.added_index]; exact ⟨le_rfl, by omega⟩)

theorem row_ladder (v : RelativeLadderLayer.Point (X := Field I.right.scheme I.left.scheme) (Q := Catalogue X 1)) :
    (build I X T hA hB hC t ht).rows.E c (O.ladderArgument v) =
      SupportLadderRows.image (RelativeLadderLayer.ranks (fields X 1)) (anchor I X T hA hB hC O.birth O.height O.member)
        (LadderScalarRendering.level (LadderScalarRendering.values (fields X (O.birth + 2) O.member)) (ceiling I O.birth)) v :=
  (O.row_base_source _ _).trans (source_ladder I X T hA hB hC O.birth O.height O.member v)

theorem row_shadow_sup (f : Field I.right.scheme I.left.scheme) :
    (Finset.univ : Finset (Catalogue X 1)).sup (fun b => (build I X T hA hB hC t ht).rows.E c (O.ladderArgument (SupportLadderRows.shadow b f))) =
      fields X (O.birth + 2) O.member f := by
  simp only [Origin.ladderArgument, O.row_base_source]; exact source_shadow_sup I X T hA hB hC O.birth O.height O.member f

theorem row_spare :
    (build I X T hA hB hC t ht).rows.E c (O.ladderArgument (SupportLadderRows.leaf (Nat.succ_pos _) (anchor I X T hA hB hC O.birth O.height O.member))) =
      ceiling I O.birth :=
  (O.row_base_source _ _).trans (source_spare I X T hA hB hC O.birth O.height O.member)

theorem row_ceiling_at (i : ℕ) (hi : 1 ≤ i) (hib : i ≤ O.birth + 2) :
    ∃ d : (build I X T hA hB hC t ht).carrier.below ((build I X T hA hB hC t ht).carrier.cell c),
      (build I X T hA hB hC t ht).carrier.cell d.1 = (A, i) ∧ (build I X T hA hB hC t ht).rows.E c d = ceiling I O.birth := by
  obtain ⟨d, hd, hv⟩ := source_ceiling_at I X T hA hB hC O.birth O.height O.member i hi hib
  let e : (build I X T hA hB hC O.birth O.height).carrier.below
      ((build I X T hA hB hC O.birth O.height).carrier.cell (owner I X T hA hB hC O.birth O.height O.member)) :=
    ⟨d, by rw [hd, GrowthPaddedNativeRows.owner_index]; exact ⟨le_rfl, hib⟩⟩
  exact ⟨O.domain e, (congrArg _ (O.domain_val e)).trans ((O.index d).trans hd), (O.row e).trans hv⟩

end Origin
end GrowthPaddedOwnerProvenance

end
end VaughtConjecture.Knight
