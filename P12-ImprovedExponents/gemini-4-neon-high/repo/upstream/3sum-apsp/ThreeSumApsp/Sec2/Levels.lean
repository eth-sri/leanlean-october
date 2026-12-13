/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperStatements

@[expose] public section

open Finset

namespace ThreeSumApsp

variable {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m)

theorem innerLevel_mem (k : Fin m) : innerLevel Q hQ k ∈ Q := Q.orderEmbOfFin_mem hQ k
theorem outerLevel_notMem (k : Fin (L - m)) : outerLevel Q hQ k ∉ Q :=
  mem_compl.mp (Qᶜ.orderEmbOfFin_mem (card_compl_of_card_eq Q hQ) k)
theorem exists_innerLevel {ℓ : Fin L} (hℓ : ℓ ∈ Q) : ∃ k, innerLevel Q hQ k = ℓ :=
  (Q.range_orderEmbOfFin hQ).ge hℓ
theorem exists_outerLevel {ℓ : Fin L} (hℓ : ℓ ∉ Q) : ∃ k, outerLevel Q hQ k = ℓ :=
  (Qᶜ.range_orderEmbOfFin (card_compl_of_card_eq Q hQ)).ge (mem_coe.mpr (mem_compl.mpr hℓ))

theorem innerLevel_congr {Q' : Finset (Fin L)} (h : Q' = Q) (hQ' : Q'.card = m) :
    innerLevel Q' hQ' = innerLevel Q hQ := by subst h; rfl

theorem outerLevel_congr {Q' : Finset (Fin L)} (h : Q' = Q) (hQ' : Q'.card = m) :
    outerLevel Q' hQ' = outerLevel Q hQ := by subst h; rfl

theorem forall_level_iff {P : Fin L → Prop} :
    (∀ ℓ, P ℓ) ↔ (∀ k, P (innerLevel Q hQ k)) ∧ ∀ k, P (outerLevel Q hQ k) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun ⟨hin, hout⟩ ℓ =>
    if hℓ : ℓ ∈ Q then let ⟨k, hk⟩ := exists_innerLevel Q hQ hℓ; hk ▸ hin k
    else let ⟨k, hk⟩ := exists_outerLevel Q hQ hℓ; hk ▸ hout k⟩

theorem filter_eq_iff_forall_level {P : Fin L → Prop} [DecidablePred P] :
    univ.filter P = Q ↔ (∀ k, P (innerLevel Q hQ k)) ∧ ∀ k, ¬ P (outerLevel Q hQ k) := by
  simp only [Finset.ext_iff, forall_level_iff Q hQ, mem_filter, mem_univ, true_and,
    innerLevel_mem, outerLevel_notMem, iff_true, iff_false]

theorem filter_eq_of_forall_innerLevel {P : Fin L → Prop} [DecidablePred P]
    (hin : ∀ k, P (innerLevel Q hQ k)) (hcard : (univ.filter P).card = m) : univ.filter P = Q :=
  (eq_of_subset_of_card_le (fun _ hℓ => let ⟨k, hk⟩ := exists_innerLevel Q hQ hℓ; mem_filter.mpr ⟨mem_univ _, hk ▸ hin k⟩)
    (hcard.trans hQ.symm).le).symm

variable {α : Type*}

def glue (f : Fin m → α) (g : Fin (L - m) → α) : Fin L → α := fun ℓ =>
  if hℓ : ℓ ∈ Q then f ((Q.orderIsoOfFin hQ).symm ⟨ℓ, hℓ⟩)
  else g ((Qᶜ.orderIsoOfFin (card_compl_of_card_eq Q hQ)).symm ⟨ℓ, mem_compl.mpr hℓ⟩)

@[simp] theorem glue_innerLevel (f : Fin m → α) (g : Fin (L - m) → α) (k : Fin m) :
    glue Q hQ f g (innerLevel Q hQ k) = f k := by
  rw [glue, dif_pos (innerLevel_mem Q hQ k)]
  exact congrArg f ((OrderIso.symm_apply_eq _).mpr (Subtype.ext rfl))

@[simp] theorem glue_outerLevel (f : Fin m → α) (g : Fin (L - m) → α) (k : Fin (L - m)) :
    glue Q hQ f g (outerLevel Q hQ k) = g k := by
  rw [glue, dif_neg (outerLevel_notMem Q hQ k)]
  exact congrArg g ((OrderIso.symm_apply_eq _).mpr (Subtype.ext rfl))

variable {f f' : Fin m → α} {g g' : Fin (L - m) → α}

theorem eq_glue_iff {u : Fin L → α} :
    u = glue Q hQ f g ↔ (∀ k, u (innerLevel Q hQ k) = f k) ∧ ∀ k, u (outerLevel Q hQ k) = g k := by
  simp only [funext_iff, forall_level_iff Q hQ, glue_innerLevel, glue_outerLevel]

theorem glue_inj : glue Q hQ f g = glue Q hQ f' g' ↔ f = f' ∧ g = g' := by
  rw [eq_glue_iff]; simp only [glue_innerLevel, glue_outerLevel, funext_iff]

theorem map_glue {β : Type*} (φ : α → β) :
    (fun ℓ => φ (glue Q hQ f g ℓ)) = glue Q hQ (fun k => φ (f k)) (fun k => φ (g k)) := by
  simp only [eq_glue_iff, glue_innerLevel, glue_outerLevel, implies_true, and_self]

theorem filter_glue (IsInner : α → Prop) [DecidablePred IsInner]
    (hf : ∀ k, IsInner (f k)) (hg : ∀ k, ¬ IsInner (g k)) :
    (univ.filter fun ℓ => IsInner (glue Q hQ f g ℓ)) = Q := by
  simpa only [filter_eq_iff_forall_level Q hQ, glue_innerLevel, glue_outerLevel] using And.intro hf hg

theorem glue_index (IsInner : α → Prop) [DecidablePred IsInner] {I O : Type*}
    {inner : I → α} {outer : O → α} {innerIndex : α → I} {outerIndex : α → O}
    (hI : ∀ s, IsInner s → inner (innerIndex s) = s) (hO : ∀ s, ¬ IsInner s → outer (outerIndex s) = s)
    {u : Fin L → α} (hu : (univ.filter fun ℓ => IsInner (u ℓ)) = Q) :
    u = glue Q hQ (fun k => inner (innerIndex (u (innerLevel Q hQ k))))
      (fun k => outer (outerIndex (u (outerLevel Q hQ k)))) := by
  obtain ⟨hin, hout⟩ := (filter_eq_iff_forall_level Q hQ).mp hu
  exact (eq_glue_iff Q hQ).mpr ⟨fun k => (hI _ (hin k)).symm, fun k => (hO _ (hout k)).symm⟩

def leftStrOf (r : OuterStr L m) (π : InnerStr m) : LeftStr L :=
  glue Q hQ (fun k => .p (π k).1 (π k).2) (fun k => .x (r k))
def rightStrOf (π : InnerStr m) (c : OuterStr L m) : RightStr L :=
  glue Q hQ (fun k => .q (π k).1 (π k).2) (fun k => .y (c k))
def outStrOf (r c : OuterStr L m) : OutStr L :=
  glue Q hQ (fun _ => .z0) (fun k => .z (r k) (c k))

@[simp] theorem innerSetL_leftStrOf (r : OuterStr L m) (π : InnerStr m) :
    innerSetL (leftStrOf Q hQ r π) = Q := filter_glue Q hQ LeftVar.IsInner (fun _ => trivial) fun _ => id
@[simp] theorem innerSetR_rightStrOf (π : InnerStr m) (c : OuterStr L m) :
    innerSetR (rightStrOf Q hQ π c) = Q := filter_glue Q hQ RightVar.IsInner (fun _ => trivial) fun _ => id
@[simp] theorem innerSetO_outStrOf (r c : OuterStr L m) :
    innerSetO (outStrOf Q hQ r c) = Q := filter_glue Q hQ OutVar.IsInner (fun _ => trivial) fun _ => id

@[simp] theorem outerPartL_leftStrOf (r : OuterStr L m) (π : InnerStr m)
    (h : (innerSetL (leftStrOf Q hQ r π)).card = m) : outerPartL (leftStrOf Q hQ r π) h = r := by
  funext k; unfold outerPartL; rw [outerLevel_congr Q hQ (innerSetL_leftStrOf Q hQ r π),
    leftStrOf, glue_outerLevel]; rfl

@[simp] theorem innerPartL_leftStrOf (r : OuterStr L m) (π : InnerStr m)
    (h : (innerSetL (leftStrOf Q hQ r π)).card = m) : innerPartL (leftStrOf Q hQ r π) h = π := by
  funext k; unfold innerPartL; rw [innerLevel_congr Q hQ (innerSetL_leftStrOf Q hQ r π),
    leftStrOf, glue_innerLevel]; rfl

@[simp] theorem innerPartR_rightStrOf (π : InnerStr m) (c : OuterStr L m)
    (h : (innerSetR (rightStrOf Q hQ π c)).card = m) : innerPartR (rightStrOf Q hQ π c) h = π := by
  funext k; unfold innerPartR; rw [innerLevel_congr Q hQ (innerSetR_rightStrOf Q hQ π c),
    rightStrOf, glue_innerLevel]; rfl

@[simp] theorem outerPartR_rightStrOf (π : InnerStr m) (c : OuterStr L m)
    (h : (innerSetR (rightStrOf Q hQ π c)).card = m) : outerPartR (rightStrOf Q hQ π c) h = c := by
  funext k; unfold outerPartR; rw [outerLevel_congr Q hQ (innerSetR_rightStrOf Q hQ π c),
    rightStrOf, glue_outerLevel]; rfl

theorem leftStr_eq_leftStrOf {Q : Finset (Fin L)} (hQ : Q.card = m) {u : LeftStr L}
    (hu : innerSetL u = Q) (h : (innerSetL u).card = m) :
    u = leftStrOf Q hQ (outerPartL u h) (innerPartL u h) := by
  subst hu
  refine glue_index _ h LeftVar.IsInner (inner := fun π : Fin 2 × Fin 2 => .p π.1 π.2) ?_ ?_ rfl
  · rintro (i | ⟨i, j⟩) hs; exacts [hs.elim, rfl]
  · rintro (i | ⟨i, j⟩) hs; exacts [rfl, (hs trivial).elim]

theorem rightStr_eq_rightStrOf {Q : Finset (Fin L)} (hQ : Q.card = m) {v : RightStr L}
    (hv : innerSetR v = Q) (h : (innerSetR v).card = m) :
    v = rightStrOf Q hQ (innerPartR v h) (outerPartR v h) := by
  subst hv
  refine glue_index _ h RightVar.IsInner (inner := fun π : Fin 2 × Fin 2 => .q π.1 π.2) ?_ ?_ rfl
  · rintro (j | ⟨i, j⟩) ht; exacts [ht.elim, rfl]
  · rintro (j | ⟨i, j⟩) ht; exacts [rfl, (ht trivial).elim]

theorem leftStrOf_inj {Q : Finset (Fin L)} {hQ : Q.card = m} {r r' : OuterStr L m} {π π' : InnerStr m} :
    leftStrOf Q hQ r π = leftStrOf Q hQ r' π' ↔ r = r' ∧ π = π' :=
  ⟨fun h => let ⟨hp, hx⟩ := (glue_inj Q hQ).mp h
    ⟨funext fun k => LeftVar.x.inj (congrFun hx k),
     funext fun k => Prod.ext (LeftVar.p.inj (congrFun hp k)).1 (LeftVar.p.inj (congrFun hp k)).2⟩,
   by rintro ⟨rfl, rfl⟩; rfl⟩

end ThreeSumApsp
