/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GradeCutLayerRows
public import VaughtConjecture.Knight.SeparatedSourceLayerCarrier
public import VaughtConjecture.Knight.ReceivingCatalogueIncidences

/-! # The first relative mixed layer

Append actual grade-one rungs and shadows to a proper inherited boundary.
The inputs are scalar sections lawful on that boundary, not lawful physical
predecessor vectors. Rank postprocessing constructs their incidences with all
inherited grade-one owners, including long rows. Every shadow, including a
zero-rank shadow, has a separately installed same-source ceiling leaf.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.RelativeLadderLayer
open Transform Value ExtOrd LadderScalarRendering
noncomputable section

variable {ι X Q : Type*} [DecidableEq ι] [Fintype X] [Fintype Q] {A : Finset ι}
variable (D : CellScheme A) (sem : Semantics D) (hA : 0 < A.card)
variable (field : Cell D → X) (fields : Q → X → ExtOrd)

def ranks (a : Q) (x : X) : ℕ := fieldRank (fields a) x
def rungs : ℕ := Fintype.card X + 1
abbrev Point := SupportLadderRows.Point (rungs (X := X)) X Q
abbrev carrier := SourceLayerCarrier.scheme D (Point (X := X) (Q := Q)) 1 Nat.one_pos hA
abbrev old (d : Cell D) : Cell (carrier D hA (X := X) (Q := Q)) :=
  SourceLayerCarrier.toCell D (Point) 1 Nat.one_pos hA (.inl d)
abbrev added (v : Point (X := X) (Q := Q)) : Cell (carrier D hA (X := X) (Q := Q)) :=
  SourceLayerCarrier.toCell D (Point) 1 Nat.one_pos hA (.inr v)
abbrev view := SourceLayerCarrier.toOcc D (Point (X := X) (Q := Q)) 1 Nat.one_pos hA

theorem old_index (d) : (carrier D hA (X := X) (Q := Q)).cell (old D hA d) = D.cell d :=
  SourceLayerCarrier.cell_toCell D _ 1 Nat.one_pos hA _
theorem added_index (v) :
    (carrier D hA (X := X) (Q := Q)).cell (added D hA v) = (A, 1) :=
  SourceLayerCarrier.cell_toCell D _ 1 Nat.one_pos hA _

theorem cell_cases (d : Cell (carrier D hA (X := X) (Q := Q))) :
    (∃ c, d = old D hA c) ∨ ∃ v, d = added D hA v := by
  cases he : view D hA d with
  | inl
  | inr =>
      grind [SourceLayerCarrier.toCell_toOcc]

def rankIndex (a : Q) (d : Cell (carrier D hA (X := X) (Q := Q))) : ℕ :=
  match view D hA d with
  | .inl c => ranks fields a (field c)
  | .inr v => SupportLadderRows.index (ranks fields) a v

@[simp] theorem rankIndex_old (a d) :
    rankIndex D hA field fields a (old D hA d) = ranks fields a (field d) := by
  simp [rankIndex, old, view, SourceLayerCarrier.toOcc_toCell]
@[simp] theorem rankIndex_added (a v) :
    rankIndex D hA field fields a (added D hA v) = SupportLadderRows.index (ranks fields) a v := by
  simp [rankIndex, added, view, SourceLayerCarrier.toOcc_toCell]

omit [Fintype Q] in
theorem rank_bound (a x) : ranks fields a x < rungs (X := X) :=
  Nat.lt_succ_of_le (fieldRank_le ..)

omit [Fintype Q] in
theorem rank_zero (a x) : ranks fields a x = 0 ↔ fields a x = ⊥ := by
  constructor
  · intro hz
    by_contra hn
    have hh := rank_pos (mem_values.mpr ⟨hn, x, rfl⟩)
    change 0 < ranks fields a x at hh
    omega
  intro hz
  change rank _ (fields a x) = 0
  grind [rank_bot, bot_not_values]

theorem rankIndex_bound (a d) :
    rankIndex D hA field fields a d ≤ rungs (X := X) := by
  unfold rankIndex
  split
  · exact (rank_bound fields ..).le
  exact SupportLadderRows.index_le ..

theorem rankIndex_agreement (a b d) :
    min (rankIndex D hA field fields a d)
        (FiniteProfileControllers.cut (rungs (X := X)) (ranks fields a) (ranks fields b)) =
      min (rankIndex D hA field fields b d)
        (FiniteProfileControllers.cut (rungs (X := X)) (ranks fields a) (ranks fields b)) := by
  unfold rankIndex
  split
  · exact FiniteProfileControllers.agree_cut ..
  grind [SupportLadderRows.index_agreement]

def image (a : Q) (f : ℕ → ExtOrd) (d : Cell (carrier D hA (X := X) (Q := Q))) : ExtOrd :=
  f (rankIndex D hA field fields a d)

def ladderRow (v : Point (X := X) (Q := Q)) : Cell (carrier D hA (X := X) (Q := Q)) → ExtOrd :=
  image D hA field fields (SupportLadderRows.parent v)
    (SupportLadderRows.source (SupportLadderRows.ceiling (ranks fields) v))

variable (hp : ∀ d : Cell D, D.scope d ≠ A)

abbrev separated := SeparatedSourceLayerCarrier.separated_of_proper D 1 hp
abbrev ownerEquiv := SeparatedSourceLayerCarrier.ownerEquiv D
  (Point (X := X) (Q := Q)) 1 Nat.one_pos hA (separated D hp)
abbrev base := SeparatedSourceLayerCarrier.base D
  (Point (X := X) (Q := Q)) 1 Nat.one_pos hA (separated D hp) sem

theorem below_grade_one (v)
    (d : (carrier D hA).below
      ((carrier D hA (X := X) (Q := Q)).cell (added D hA v))) :
    (carrier D hA (X := X) (Q := Q)).grade d.1 = 1 :=
  le_antisymm (by simpa only [CellScheme.grade, added_index] using d.2.2)
    ((carrier D hA).grade_pos d.1)

def rows : Semantics (carrier D hA (X := X) (Q := Q)) where
  E c d := match view D hA c with
    | .inl _ => (base D sem hA hp).E c d
    | .inr v => ladderRow D hA field fields v d.1
  orderly c d := by
    dsimp
    split
    · exact (base D sem hA hp).orderly c d
    rename_i v h
    have hc : c = added D hA v := by
      grind [SourceLayerCarrier.toCell_toOcc]
    rw [below_grade_one D hA v ⟨d.1, by grind⟩]
    exact (SupportLadderRows.source_visible ..).symm

theorem row_added (v d) :
    (rows D sem hA field fields hp).E (added D hA v) d = ladderRow D hA field fields v d.1 := by
  simp [rows]

theorem row_old (c d) :
    (rows D sem hA field fields hp).E _ d = (base D sem hA hp).E (old D hA c) d := by
  simp [rows]

theorem inherited_row (c d) :
    (rows D sem hA field fields hp).E (old D hA c) (ownerEquiv D hA hp c d) = sem.E c d := by
  grind [row_old, SeparatedSourceLayerCarrier.base_old]

theorem old_respects_iff (c)
    (p : (carrier D hA).below
      ((carrier D hA).cell (old D hA c)) → ExtOrd) :
    RespectsSemanticsBelow (rows D sem hA field fields hp) _ p ↔
      RespectsSemanticsBelow sem _ (p ∘ ownerEquiv D hA hp c) := by
  have he (d : (carrier D hA).below
      ((carrier D hA (X := X) (Q := Q)).cell (old D hA c))) :
      (rows D sem hA field fields hp).E d.1 = (base D sem hA hp).E d.1 := by
    obtain ⟨d, rfl⟩ := (ownerEquiv D hA hp c).surjective d
    exact funext (row_old D sem hA field fields hp d.1)
  rw [← SeparatedSourceLayerCarrier.base_respects_iff]
  constructor <;> intro h <;> refine ⟨h.orderly, ?_, h.availability⟩
  · intro d
    simpa [he] using h.locality d
  intro d
  rw [he]
  exact h.locality d

omit [Fintype Q] in
/-- The original-lawful input, not a completed physical source, supplies all
rank-coded old incidences. Long rows are handled by finite bottom reflection. -/
theorem rank_respects (a)
    (ha : RespectsSemanticsBelow sem (A, 1) fun d => fields a (field d.1)) (t) :
    RespectsSemanticsBelow sem (A, 1)
      fun d => SupportLadderRows.source t (ranks fields a (field d.1)) := by
  have hg (d : D.below (A, 1)) : D.grade d.1 = 1 := le_antisymm d.2.2 (D.grade_pos d.1)
  refine ⟨fun d => by
    grind [SupportLadderRows.source_visible], ?_, ?_⟩
  · intro c
    have hgc (d : D.below _) : D.grade d.1 = 1 :=
      le_antisymm (d.2.2.trans c.2.2) (D.grade_pos d.1)
    have hgrade := funext hgc
    rw [hgrade]
    by_cases t = 0
    · grind [SupportLadderRows.source_bot_iff, TransformsTo.to_bot]
    let f := fun x => SupportLadderRows.source t (rank (values (fields a)) x)
    have hm : Monotone f := (SupportLadderRows.source_mono t).comp (rank_mono _)
    have hz (x : X) : f (fields a x) = ⊥ ↔ fields a x = ⊥ := by
      change SupportLadderRows.source t (ranks fields a x) = ⊥ ↔ _
      grind [SupportLadderRows.source_bot_iff, rank_zero]
    have hl := ha.locality c
    rw [hgrade] at hl
    have hout := ReceivingCatalogueIncidences.postprocess hl
      (fun d => by simpa only [hgc d] using (sem.orderly c.1 d).symm) hm (by
      grind [rank_bot, bot_not_values, SupportLadderRows.source_zero])
      (by grind [SupportLadderRows.source_visible])
      (by grind)
    simpa only [hm.map_min, f, ranks, fieldRank] using hout
  intro c v hs hgr
  obtain ⟨w, hw, hcw⟩ := ha.availability c v hs hgr
  exact ⟨w, hw, SupportLadderRows.source_mono t (rank_mono _ hcw)⟩

/-- Locality at every installed rung, on its complete actual domain. -/
theorem image_locality (a : Q) (f : ℕ → ExtOrd) (hf : Monotone f) (h0 : f 0 = ⊥)
    (hv : ∀ i, SelfVis 1 (f i)) (hpos : ∀ i, 0 < i → i ≤ rungs (X := X) → f i ≠ ⊥)
    (v) :
    TransformsTo (fun d : (carrier D hA (Q := Q)).below
      _ =>
      (carrier D hA (Q := Q)).grade d.1)
      ((rows D sem hA field fields hp).E (added D hA v))
      (fun d => min (image D hA field fields a f d.1)
        (image D hA field fields a f (added D hA v))) := by
  let e := SupportLadderRows.index (ranks fields) a v
  have hec : e ≤ SupportLadderRows.ceiling (ranks fields) v := min_le_right _ _
  have hel : e ≤ rungs := SupportLadderRows.index_le a v
  have he (d ) :
      min (image D hA field fields a f d) (image D hA field fields a f (added D hA v)) =
        f (min (rankIndex D hA field fields (SupportLadderRows.parent v) d) e) := by
    simp only [image, rankIndex_added, ← hf.map_min]
    apply congrArg f
    have hag := rankIndex_agreement D hA field fields a (SupportLadderRows.parent v) d
    grind [SupportLadderRows.index]
  rw [show (fun d : (carrier D hA (X := X)).below
      _ =>
    (carrier D hA).grade d.1) = (fun _ => 1) from by grind [below_grade_one]]
  rw [funext (row_added D sem hA field fields hp v),
    show (fun d : (carrier D hA).below
        _ =>
      min _
        _) =
      (fun d => f (min (rankIndex D hA field fields (SupportLadderRows.parent v) d.1) e))
      from by grind]
  simp only [ladderRow, image]
  by_cases hz : e = 0
  · grind [TransformsTo.to_bot]
  · have ht := SupportLadderRows.transforms_positive
      (fun d : (carrier D hA (X := X) (Q := Q)).below
        ((carrier D hA (X := X) (Q := Q)).cell (added D hA v)) =>
        rankIndex D hA field fields (SupportLadderRows.parent v) d.1)
      (SupportLadderRows.ceiling (ranks fields) v) (fun i => f (min i e))
      (fun _ _ h => hf (by omega)) (by assumption) (by grind)
      (by grind)
    grind

theorem image_respects {j : ℕ} (a : Q) (f : ℕ → ExtOrd) (hf : Monotone f) (h0 : f 0 = ⊥)
    (hv : ∀ i, SelfVis 1 (f i)) (hpos : ∀ i, 0 < i → i ≤ rungs (X := X) → f i ≠ ⊥)
    (hold : RespectsSemanticsBelow sem (A, j) (fun d => f (ranks fields a (field d.1)))) :
    RespectsSemanticsBelow (rows D sem hA field fields hp) (A, j)
      (fun d => image D hA field fields a f d.1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d
    rcases cell_cases D hA d.1 with ⟨x, hx⟩ | ⟨v, hv'⟩
    · have hxd : GradedLe (D.cell x) (A, j) := by
        grind [old_index]
      simpa only [hx, CellScheme.grade, old_index, image, rankIndex_old] using
        hold.orderly ⟨x, hxd⟩
    · change _ = extVisibilityReplace _ ((carrier D hA).grade d.1) _
      simp only [hv', CellScheme.grade, added_index]
      exact (hv _).symm
  · intro c
    rcases cell_cases D hA c.1 with ⟨x, hx⟩ | ⟨v, hv'⟩
    · have hxc : GradedLe (D.cell x) (A, j) := by
        grind [old_index]
      have hl := RespectsSemanticsBelow.mono hxc hold
      have hphysical : RespectsSemanticsBelow (rows D sem hA field fields hp)
          ((carrier D hA (X := X) (Q := Q)).cell (old D hA x))
          (fun d => image D hA field fields a f d.1) := by
        apply (old_respects_iff D sem hA field fields hp x _).mpr
        simpa only [Function.comp_def, ownerEquiv,
          SeparatedSourceLayerCarrier.ownerEquiv_val, image, rankIndex_old,
          CellScheme.below.mono] using hl
      have hh := hphysical.locality ⟨old D hA x, GradedLe.refl _⟩
      rcases c with ⟨c, hc⟩
      dsimp only at hx
      subst c
      assumption
    · rcases c with ⟨c, hc⟩
      dsimp only at hv'
      subst c
      exact image_locality D sem hA field fields hp a f hf h0 hv hpos v
  · intro c t hs hgr
    rcases cell_cases D hA t.1 with ⟨x, hx⟩ | ⟨v, hv'⟩
    · have hct : GradedLe ((carrier D hA (X := X) (Q := Q)).cell c.1)
          ((carrier D hA (X := X) (Q := Q)).cell (old D hA x)) := hx ▸ ⟨hs, hgr.le⟩
      obtain ⟨y, hy⟩ := (ownerEquiv D hA hp x).surjective ⟨c.1, hct⟩
      have hy' : c.1 = old D hA y.1 := (congrArg Subtype.val hy).symm
      have hx' : GradedLe (D.cell x) (A, j) := by grind [old_index]
      have hscope : D.scope y.1 ⊆ D.scope x := by
        grind [CellScheme.scope, old_index]
      have hgrade : D.grade y.1 = D.grade x := by
        grind [CellScheme.grade, old_index]
      obtain ⟨w, hw, hle⟩ := hold.availability ⟨y.1, y.2.trans hx'⟩ ⟨x, hx'⟩ hscope hgrade
      refine ⟨⟨old D hA w.1, by grind [old_index]⟩, ?_, ?_⟩
      all_goals grind [old_index, image, rankIndex_old]
    · let leaf : Point (X := X) (Q := Q) := SupportLadderRows.leaf (Nat.succ_pos _) a
      refine ⟨⟨added D hA leaf, by grind [added_index]⟩, ?_, ?_⟩
      · grind [added_index]
      · change f _ ≤ f _
        apply hf
        grind [rankIndex_added, SupportLadderRows.index_leaf, FiniteProfileControllers.cut_refl, rankIndex_bound]

/-- All new long rows are lawful on the installed lower domain, rather than
only on the abstract ladder table. -/
theorem ladder_respects
    (hinput : ∀ a, RespectsSemanticsBelow sem (A, 1) fun d => fields a (field d.1))
    (v) :
    RespectsSemanticsBelow (rows D sem hA field fields hp) (A, 1)
      fun d => ladderRow D hA field fields v d.1 := by
  by_cases SupportLadderRows.ceiling (ranks fields) v = 0
  · have hz (d ) :
        ladderRow D hA field fields v d = ⊥ := (SupportLadderRows.source_bot_iff ..).mpr (by omega)
    simp_all
    exact ⟨fun _ => rfl, by grind [TransformsTo.to_bot],
      by grind⟩
  exact image_respects D sem hA field fields hp _ _
    (SupportLadderRows.source_mono _) (SupportLadderRows.source_zero _)
    (SupportLadderRows.source_visible _) (by grind [SupportLadderRows.source_bot_iff])
    (by simp_all [rank_respects])

theorem consistent (hs : sem.IsConsistent)
    (hinput : ∀ a, RespectsSemanticsBelow sem (A, 1) fun d => fields a (field d.1)) :
    (rows D sem hA field fields hp).IsConsistent := by
  intro c
  rcases cell_cases D hA c with ⟨c, rfl⟩ | ⟨v, rfl⟩
  · apply (old_respects_iff D sem hA field fields hp c _).mpr
    simpa only [Function.comp_def, inherited_row] using hs c
  convert GradeCutLayerRows.cast_respects _
    _ (added_index D hA v).symm
    (ladder_respects D sem hA field fields hp hinput v) using 1
  grind [row_added]

theorem coded (hs : sem.IsCoded) : (rows D sem hA field fields hp).IsCoded := by
  intro c d
  rcases cell_cases D hA c with ⟨c, rfl⟩ | ⟨v, rfl⟩
  · obtain ⟨d, rfl⟩ := (ownerEquiv D hA hp c).surjective d
    rw [inherited_row]
    simpa only [CellScheme.grade, old_index] using hs c d
  rw [row_added]
  simpa only [CellScheme.grade, added_index, ladderRow, image] using
    SupportLadderRows.source_coded ..

end
end VaughtConjecture.Knight.RelativeLadderLayer
