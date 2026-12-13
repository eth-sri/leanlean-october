/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GradeCutBoundary
public import VaughtConjecture.Knight.SeparatedSourceLayerCarrier

/-! # Admitting higher proper owners alongside a constructed lower layer -/

@[expose] public section

namespace VaughtConjecture.Knight
open Transform Value ExtOrd SourceLayerCarrier
noncomputable section

namespace GradeCutLayerCarrier

variable {ι : Type*} [DecidableEq ι] {A : Finset ι}
variable (D : CellScheme A) (Q : Type*) [Fintype Q] (j : ℕ) (hj : 0 < j) (hA : j ≤ A.card)

abbrev small := scheme (GradeCutBoundary.scheme D j) Q j hj hA
abbrev enlarged := scheme D Q j hj hA

def embedOcc : Cell (GradeCutBoundary.scheme D j) ⊕ Q → Cell D ⊕ Q :=
  Sum.map (GradeCutBoundary.toCell D j) id

def embed (d : Cell (small D Q j hj hA)) : Cell (enlarged D Q j hj hA) :=
  toCell D Q j hj hA (embedOcc D Q j (toOcc (GradeCutBoundary.scheme D j) Q j hj hA d))

theorem embed_toCell (x : Cell (GradeCutBoundary.scheme D j) ⊕ Q) :
    embed D Q j hj hA (toCell (GradeCutBoundary.scheme D j) Q j hj hA x) =
      toCell D Q j hj hA (embedOcc D Q j x) := by
  simp only [embed, toOcc_toCell]

theorem embed_cell (d : Cell (small D Q j hj hA)) :
    (enlarged D Q j hj hA).cell (embed D Q j hj hA d) = (small D Q j hj hA).cell d := by
  rw [embed, cell_toCell, cell_eq]
  cases toOcc (GradeCutBoundary.scheme D j) Q j hj hA d <;> rfl

theorem embed_injective : Function.Injective (embed D Q j hj hA) := fun _ _ h =>
  (enumeration (GradeCutBoundary.scheme D j) Q j hj hA).symm.injective <|
    (Sum.map_injective.mpr ⟨(GradeCutBoundary.toCell D j).injective, Function.injective_id⟩)
      ((enumeration D Q j hj hA).injective h)

theorem exhaustive (d : Cell (enlarged D Q j hj hA))
    (hd : (enlarged D Q j hj hA).grade d ≤ j) : ∃ c, embed D Q j hj hA c = d := by
  cases he : toOcc D Q j hj hA d with
  | inl c =>
    obtain ⟨a, ha⟩ := GradeCutBoundary.exhaustive D j (by simpa only [CellScheme.grade, cell_eq, he, index] using hd)
    refine ⟨toCell (GradeCutBoundary.scheme D j) Q j hj hA (.inl a), ?_⟩
    rw [embed_toCell]; change toCell D Q j hj hA (.inl (GradeCutBoundary.toCell D j a)) = d
    rw [ha, ← he, toCell_toOcc]
  | inr q =>
    refine ⟨toCell (GradeCutBoundary.scheme D j) Q j hj hA (.inr q), ?_⟩
    rw [embed_toCell]; change toCell D Q j hj hA (.inr q) = d; rw [← he, toCell_toOcc]

def belowEquiv (BJ : Finset ι × ℕ) (hBJ : BJ.2 ≤ j) :
    (small D Q j hj hA).below BJ ≃ (enlarged D Q j hj hA).below BJ :=
  Equiv.ofBijective (fun d => ⟨embed D Q j hj hA d.1, by simpa only [embed_cell] using d.2⟩) ⟨
    fun _ _ h => Subtype.ext (embed_injective D Q j hj hA (congrArg Subtype.val h)),
    fun d => let ⟨c, hc⟩ := exhaustive D Q j hj hA d.1 (d.2.2.trans hBJ)
      ⟨⟨c, by simpa only [← embed_cell D Q j hj hA c, hc] using d.2⟩, Subtype.ext hc⟩⟩

abbrev ownerEquiv (hp : ∀ d : Cell D, D.scope d ≠ A) (c : Cell D) :=
  SeparatedSourceLayerCarrier.ownerEquiv D Q j hj hA
    (SeparatedSourceLayerCarrier.separated_of_proper D j hp) c

def properEquiv (BJ : Finset ι × ℕ) (hB : ¬ A ⊆ BJ.1) :
    D.below BJ ≃ (enlarged D Q j hj hA).below BJ :=
  Equiv.ofBijective (fun d => ⟨toCell D Q j hj hA (.inl d.1), by simpa only [cell_toCell, index] using d.2⟩) ⟨
    fun _ _ h => Subtype.ext ((old_order D Q j hj hA).injective (congrArg Subtype.val h)),
    fun d => by
      cases he : toOcc D Q j hj hA d.1 with
      | inl c =>
        refine ⟨⟨c, by simpa only [cell_eq, he, index] using d.2⟩, Subtype.ext ?_⟩
        change toCell D Q j hj hA (.inl c) = d.1; rw [← he, toCell_toOcc]
      | inr q => exact (hB (by simpa only [CellScheme.scope, cell_eq, he, index] using d.2.1)).elim⟩

end GradeCutLayerCarrier

namespace GradeCutLayerRows
open GradeCutLayerCarrier

variable {ι : Type*} [DecidableEq ι] {A : Finset ι}
variable (D : CellScheme A) (Q : Type*) [Fintype Q] (j : ℕ) (hj : 0 < j) (hA : j ≤ A.card)
variable (hp : ∀ d : Cell D, D.scope d ≠ A)
variable (sem : Semantics D) (low : Semantics (small D Q j hj hA))

local notation "Sm" => small D Q j hj hA
local notation "En" => enlarged D Q j hj hA
local notation "emb" => embed D Q j hj hA
local notation "bEq" => belowEquiv D Q j hj hA
local notation "oEq" => ownerEquiv D Q j hj hA hp

include hp in
theorem proper_scope (c : Cell D) : ¬ A ⊆ D.scope c :=
  fun hc => hp c (Finset.Subset.antisymm (D.isPlan.subset_of_mem (D.scope_mem_plan c)) hc)

def oldBelow (c : Cell D) := properEquiv D Q j hj hA (D.cell c) (proper_scope D hp c)

def rowAt (x : Cell D ⊕ Q) : (En).below (index D Q j x) → ExtOrd :=
  match x with
  | .inl c => fun d => sem.E c ((oldBelow D Q j hj hA hp c).symm d)
  | .inr q => fun d => low.E (toCell (GradeCutBoundary.scheme D j) Q j hj hA (.inr q))
      ⟨((bEq (A, j) le_rfl).symm d).1, by simpa only [cell_toCell, index] using ((bEq (A, j) le_rfl).symm d).2⟩

theorem rowAt_orderly (x : Cell D ⊕ Q) (d : (En).below (index D Q j x)) :
    rowAt D Q j hj hA hp sem low x d =
      extVisibilityReplace (rowAt D Q j hj hA hp sem low x d) ((En).grade d.1) ((En).grade d.1) := by
  cases x with
  | inl a =>
    have he := congrArg Subtype.val ((oldBelow D Q j hj hA hp a).apply_symm_apply d)
    change toCell D Q j hj hA (.inl _) = d.1 at he
    exact (sem.orderly a _).trans (congrArg (fun i => extVisibilityReplace _ i i)
      (congrArg Prod.snd (by rw [← he, cell_toCell]; rfl)))
  | inr q =>
    have he := congrArg Subtype.val ((bEq (A, j) le_rfl).apply_symm_apply d)
    change emb _ = d.1 at he
    exact (low.orderly (toCell (GradeCutBoundary.scheme D j) Q j hj hA (.inr q))
      ⟨((bEq (A, j) le_rfl).symm d).1, by rw [cell_toCell]; exact ((bEq (A, j) le_rfl).symm d).2⟩).trans
      (congrArg (fun i => extVisibilityReplace _ i i) (congrArg Prod.snd (by rw [← he, embed_cell])))

def rows : Semantics (En) where
  E c d := rowAt D Q j hj hA hp sem low (toOcc D Q j hj hA c) ⟨d.1, by simpa only [← cell_eq] using d.2⟩
  orderly c d := rowAt_orderly D Q j hj hA hp sem low _ _

private theorem rowAt_congr {x y : Cell D ⊕ Q} (hxy : x = y)
    {d : (En).below (index D Q j x)} {e : (En).below (index D Q j y)} (hde : d.1 = e.1) :
    rowAt D Q j hj hA hp sem low x d = rowAt D Q j hj hA hp sem low y e := by
  subst y; rw [Subtype.ext hde]

theorem rows_toCell (x : Cell D ⊕ Q) (d : (En).below ((En).cell (toCell D Q j hj hA x))) :
    (rows D Q j hj hA hp sem low).E (toCell D Q j hj hA x) d =
      rowAt D Q j hj hA hp sem low x ⟨d.1, by simpa only [cell_toCell] using d.2⟩ :=
  rowAt_congr D Q j hj hA hp sem low (toOcc_toCell D Q j hj hA x) rfl

theorem old_row (c : Cell D) (d : D.below (D.cell c)) :
    (rows D Q j hj hA hp sem low).E (toCell D Q j hj hA (.inl c)) (oEq c d) = sem.E c d := by
  rw [rows_toCell]
  change sem.E c ((oldBelow D Q j hj hA hp c).symm ((oldBelow D Q j hj hA hp c) d)) = _
  rw [Equiv.symm_apply_apply]

theorem old_respects_iff (c : Cell D) (p : (En).below ((En).cell (toCell D Q j hj hA (.inl c))) → ExtOrd) :
    RespectsSemanticsBelow (rows D Q j hj hA hp sem low) _ p ↔
      RespectsSemanticsBelow sem (D.cell c) (p ∘ oEq c) := by
  have ht := respects_iff_of_equiv (sem' := sem) (sem := rows D Q j hj hA hp sem low) (oEq c)
    (fun d => (congrArg Prod.snd (cell_toCell D Q j hj hA (.inl d.1))).symm)
    (fun d e => by
      change D.scope d.1 ⊆ D.scope e.1 ↔
        ((En).cell (toCell D Q j hj hA (.inl d.1))).1 ⊆ ((En).cell (toCell D Q j hj hA (.inl e.1))).1
      rw [cell_toCell, cell_toCell]; rfl)
    (fun b d _ => (old_row D Q j hj hA hp sem low b.1 d).symm) (p ∘ oEq c)
  rw [show (p ∘ oEq c) ∘ (oEq c).symm = p from funext fun d => by simp only [Function.comp_apply, Equiv.apply_symm_apply]] at ht
  exact ht.symm

theorem cast_respects {B C : Finset ι × ℕ} (h : B = C) {p : D.below B → ExtOrd}
    (hr : RespectsSemanticsBelow sem B p) : RespectsSemanticsBelow sem C (fun d => p ⟨d.1, h.symm ▸ d.2⟩) := by
  subst C; exact hr

theorem respects_of_lower {p : Cell D → ExtOrd}
    (hr : ∀ c, RespectsSemanticsBelow sem (D.cell c) (fun d => p d.1)) : RespectsSemantics sem p where
  orderly c := (hr c).orderly ⟨c, GradedLe.refl _⟩
  locality c := (hr c).locality ⟨c, GradedLe.refl _⟩
  availability c t hs hg := let ⟨w, hw, hb⟩ := (hr t).availability ⟨c, hs, hg.le⟩ ⟨t, GradedLe.refl _⟩ hs hg; ⟨w.1, hw, hb⟩

def glue (p : Cell D → ExtOrd) (r : Cell (Sm) → ExtOrd) (d : Cell (En)) : ExtOrd :=
  match toOcc D Q j hj hA d with
  | .inl c => p c
  | .inr q => r (toCell (GradeCutBoundary.scheme D j) Q j hj hA (.inr q))

theorem glue_old (p : Cell D → ExtOrd) (r : Cell (Sm) → ExtOrd) (c : Cell D) :
    glue D Q j hj hA p r (toCell D Q j hj hA (.inl c)) = p c := by
  simp only [glue, toOcc_toCell]

theorem glue_embed (p : Cell D → ExtOrd) (r : Cell (Sm) → ExtOrd)
    (hr : ∀ c, r (toCell (GradeCutBoundary.scheme D j) Q j hj hA (.inl c)) = p (GradeCutBoundary.toCell D j c))
    (c : Cell (Sm)) : glue D Q j hj hA p r (emb c) = r c := by
  obtain ⟨x, rfl⟩ := (enumeration (GradeCutBoundary.scheme D j) Q j hj hA).surjective c
  change glue D Q j hj hA p r (emb (toCell (GradeCutBoundary.scheme D j) Q j hj hA x)) = _
  rw [embed_toCell]
  cases x with
  | inl c => exact (glue_old D Q j hj hA p r _).trans (hr c).symm
  | inr q => change glue D Q j hj hA p r (toCell D Q j hj hA (.inr q)) = _; simp only [glue, toOcc_toCell]; rfl

variable (hmatch : ∀ (c : Cell (GradeCutBoundary.scheme D j))
  (d : (GradeCutBoundary.scheme D j).below ((GradeCutBoundary.scheme D j).cell c)),
  low.E (toCell (GradeCutBoundary.scheme D j) Q j hj hA (.inl c))
    (ownerEquiv (GradeCutBoundary.scheme D j) Q j hj hA (GradeCutBoundary.proper D j hp) c d) =
  (GradeCutBoundary.rows D j sem).E c d)

include hmatch

theorem embedded_row (c : Cell (Sm)) (d : (Sm).below ((Sm).cell c)) :
    (rows D Q j hj hA hp sem low).E (emb c) ⟨emb d.1, by simpa only [embed_cell] using d.2⟩ = low.E c d := by
  obtain ⟨x, rfl⟩ := (enumeration (GradeCutBoundary.scheme D j) Q j hj hA).surjective c
  cases x with
  | inl a =>
    obtain ⟨e, rfl⟩ := (ownerEquiv (GradeCutBoundary.scheme D j) Q j hj hA (GradeCutBoundary.proper D j hp) a).surjective d
    exact (Semantics.E_congr' _ (embed_toCell D Q j hj hA (.inl a)) (embed_toCell D Q j hj hA (.inl e.1))).trans
      ((old_row D Q j hj hA hp sem low (GradeCutBoundary.toCell D j a)
        (GradeCutBoundary.belowEquiv D j _ (GradeCutBoundary.grade_bound D j a) e)).trans (hmatch a e).symm)
  | inr q =>
    let e : (Sm).below (A, j) := ⟨d.1, by
      have hc := d.2; change GradedLe ((Sm).cell d.1) ((Sm).cell (toCell _ Q j hj hA (.inr q))) at hc
      rwa [cell_toCell] at hc⟩
    refine (Semantics.E_congr' _ (embed_toCell D Q j hj hA (.inr q))
      (d' := ⟨emb d.1, by rw [cell_toCell, embed_cell]; exact e.2⟩) rfl).trans
      ((rows_toCell D Q j hj hA hp sem low (.inr q) _).trans ?_)
    exact low.E_congr' rfl (congrArg (fun z : (Sm).below (A, j) => z.1) ((bEq (A, j) le_rfl).symm_apply_apply e))

theorem lower_respects_iff (BJ : Finset ι × ℕ) (hBJ : BJ.2 ≤ j) (p : (Sm).below BJ → ExtOrd) :
    RespectsSemanticsBelow low BJ p ↔
      RespectsSemanticsBelow (rows D Q j hj hA hp sem low) BJ (p ∘ (bEq BJ hBJ).symm) :=
  respects_iff_of_equiv (bEq BJ hBJ)
    (fun d => (congrArg Prod.snd (embed_cell D Q j hj hA d.1)).symm)
    (fun d e => by
      change ((Sm).cell d.1).1 ⊆ ((Sm).cell e.1).1 ↔ ((En).cell (emb d.1)).1 ⊆ ((En).cell (emb e.1)).1
      rw [embed_cell, embed_cell])
    (fun b d _ => (embedded_row D Q j hj hA hp sem low hmatch b.1 d).symm) p

theorem consistent (hs : sem.IsConsistent) (hl : low.IsConsistent) :
    (rows D Q j hj hA hp sem low).IsConsistent := by
  intro c
  obtain ⟨x, rfl⟩ := (enumeration D Q j hj hA).surjective c
  cases x with
  | inl a =>
    apply (old_respects_iff D Q j hj hA hp sem low a _).mpr
    change RespectsSemanticsBelow sem (D.cell a) (fun d => (rows D Q j hj hA hp sem low).E (toCell D Q j hj hA (.inl a)) (oEq a d))
    simpa only [old_row] using hs a
  | inr q =>
    have hc := cast_respects (Sm) low (cell_toCell (GradeCutBoundary.scheme D j) Q j hj hA (.inr q))
      (hl (toCell (GradeCutBoundary.scheme D j) Q j hj hA (.inr q)))
    have hu := cast_respects (En) (rows D Q j hj hA hp sem low) (cell_toCell D Q j hj hA (.inr q)).symm
      ((lower_respects_iff D Q j hj hA hp sem low hmatch (A, j) le_rfl _).mp hc)
    convert hu using 1 <;> try rfl
    exact heq_of_eq (funext fun d => rows_toCell D Q j hj hA hp sem low (.inr q) d)

theorem glue_respects {p : Cell D → ExtOrd} {r : Cell (Sm) → ExtOrd}
    (hpr : RespectsSemantics sem p) (hr : RespectsSemantics low r)
    (hag : ∀ c, r (toCell (GradeCutBoundary.scheme D j) Q j hj hA (.inl c)) = p (GradeCutBoundary.toCell D j c)) :
    RespectsSemantics (rows D Q j hj hA hp sem low) (glue D Q j hj hA p r) := by
  apply respects_of_lower
  intro c
  obtain ⟨x, rfl⟩ := (enumeration D Q j hj hA).surjective c
  cases x with
  | inl a =>
    apply (old_respects_iff D Q j hj hA hp sem low a _).mpr
    change RespectsSemanticsBelow sem (D.cell a) (fun d => glue D Q j hj hA p r (toCell D Q j hj hA (.inl d.1)))
    simpa only [glue_old] using hpr.toBelow (D.cell a)
  | inr q =>
    let BJ := (En).cell (toCell D Q j hj hA (.inr q))
    have hBJ : BJ.2 ≤ j := by dsimp only [BJ]; rw [cell_toCell]; exact le_rfl
    have ht := (lower_respects_iff D Q j hj hA hp sem low hmatch BJ hBJ _).mp (hr.toBelow BJ)
    refine (congrArg (RespectsSemanticsBelow (rows D Q j hj hA hp sem low) BJ) (funext fun d => ?_)).mpr ht
    exact (congrArg (glue D Q j hj hA p r) (congrArg (fun z : (En).below BJ => z.1) ((bEq BJ hBJ).apply_symm_apply d))).symm.trans
      (glue_embed D Q j hj hA p r hag _)

end GradeCutLayerRows

end
end VaughtConjecture.Knight
