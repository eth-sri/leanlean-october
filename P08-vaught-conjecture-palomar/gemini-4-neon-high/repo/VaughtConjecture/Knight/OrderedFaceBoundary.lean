/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.ProfileBoundaryOrder
public import VaughtConjecture.Knight.PartialSections
public import VaughtConjecture.Knight.ExactSemanticFace

@[expose] public section

namespace VaughtConjecture.Knight.OrderedFaceBoundary
open AmalgamationPlan Transform Value ExtOrd
noncomputable section

variable {ι : Type*} [DecidableEq ι]

def pointImage {κ : Type*} [DecidableEq κ] {B : Finset ι} {C : Finset κ}
    (D : CellScheme B) (e : ι ↪ κ) (he : B.image e = C) : CellScheme C where
  plan := D.plan.image (Finset.image e)
  isPlan := he ▸ Plan.isPlan_image e D.isPlan
  card := D.card
  cell d := ((D.scope d).image e, D.grade d)
  cell_mem d := by
    obtain ⟨hm, hp, hc⟩ := Plan.mem_gradedPlan.mp (D.cell_mem d)
    refine Plan.mem_gradedPlan.mpr ⟨Finset.mem_image.mpr ⟨_, hm, rfl⟩, hp, ?_⟩
    change D.grade d ≤ (D.scope d).card at hc
    simpa only [Finset.card_image_of_injective _ e.injective] using hc

theorem pointImage_complete {κ : Type*} [DecidableEq κ] {B : Finset ι} {C : Finset κ}
    (D : CellScheme B) (e : ι ↪ κ) (he : B.image e = C) (hD : D.IsComplete) :
    (pointImage D e he).IsComplete := by
  intro BJ hBJ
  obtain ⟨hm, hp, hc⟩ := Plan.mem_gradedPlan.mp hBJ
  obtain ⟨K, hK, hKB⟩ := Finset.mem_image.mp hm
  have hj : BJ.2 ≤ K.card := by rwa [← hKB, Finset.card_image_of_injective _ e.injective] at hc
  obtain ⟨d, hd⟩ := hD (K, BJ.2) (Plan.mem_gradedPlan.mpr ⟨hK, hp, hj⟩)
  exact ⟨d, by change ((D.cell d).1.image e, (D.cell d).2) = BJ; rw [hd]; exact Prod.ext hKB rfl⟩

structure Overlap {B C : Finset ι} (D : CellScheme B) (E : CellScheme C) (k : ℕ) where
  f : Fin k ↪ Cell D
  g : Fin k ↪ Cell E
  f_mono : StrictMono f
  g_mono : StrictMono g
  shared : ∀ i, D.cell (f i) = E.cell (g i)
  left_exhaustive : ∀ d, D.scope d ⊆ C → ∃ i, f i = d
  right_exhaustive : ∀ e, E.scope e ⊆ B → ∃ i, g i = e

open Classical in
def total {B : Finset ι} {D : CellScheme B} (sem : Semantics D) (c d : Cell D) : ExtOrd :=
  if h : GradedLe (D.cell d) (D.cell c) then sem.E c ⟨d, h⟩ else ⊥

theorem total_below {B : Finset ι} {D : CellScheme B} (sem : Semantics D)
    (c : Cell D) (d : D.below (D.cell c)) : total sem c d.1 = sem.E c d := by
  rw [total, dite_eq_left d.2]; exact congrArg (sem.E c) (Subtype.ext rfl)

theorem total_outside {B : Finset ι} {D : CellScheme B} (sem : Semantics D)
    (c d : Cell D) (h : ¬ GradedLe (D.cell d) (D.cell c)) : total sem c d = ⊥ := by
  simp only [total, dite_eq_right h]

def pushRow {B C : Finset ι} {D : CellScheme B} {K : CellScheme C}
    (f : Cell D → Cell K) (sem : Semantics D) (c : Cell D) : Cell K → ExtOrd :=
  Function.extend f (total sem c) (fun _ => ⊥)

theorem pushRow_at {B C : Finset ι} {D : CellScheme B} {K : CellScheme C}
    (f : Cell D → Cell K) (hf : Function.Injective f) (sem : Semantics D) (c d : Cell D) :
    pushRow f sem c (f d) = total sem c d :=
  hf.extend_apply _ _ _

theorem pushRow_outside {B C : Finset ι} {D : CellScheme B} {K : CellScheme C}
    (f : Cell D → Cell K) (hf : Function.Injective f) (hi : ∀ d, K.cell (f d) = D.cell d)
    (sem : Semantics D) (c : Cell D) (z : Cell K) (hz : ¬ GradedLe (K.cell z) (D.cell c)) :
    pushRow f sem c z = ⊥ := by
  classical
  by_cases h : ∃ d, f d = z
  · obtain ⟨d, rfl⟩ := h
    rw [pushRow, hf.extend_apply]
    exact total_outside sem c d (by simpa only [hi] using hz)
  · exact Function.extend_apply' _ _ _ h

section Assembly
variable {A B C : Finset ι} (D : CellScheme B) (E : CellScheme C) {k : ℕ} (w : Overlap D E k)

abbrev Boundary := ProfileFaceUnion.Carrier (X := Cell D) w.g
def index : Boundary D E w → Finset ι × ℕ := ProfileFaceUnion.paste w.g D.cell E.cell
theorem index_right (e : Cell E) : index D E w (ProfileFaceUnion.right w.f w.g e) = E.cell e :=
  ProfileFaceUnion.paste_right w.f w.g w.shared e

theorem inside_left (z : Boundary D E w) (hz : (index D E w z).1 ⊆ B) :
    ∃ d, ProfileFaceUnion.left w.g d = z := by
  rcases ProfileFaceUnion.covered w.f w.g z with ⟨d, rfl⟩ | ⟨e, rfl⟩
  · exact ⟨d, rfl⟩
  · rw [index_right] at hz; obtain ⟨i, rfl⟩ := w.right_exhaustive e hz
    exact ⟨w.f i, (ProfileFaceUnion.right_shared w.f w.g i).symm⟩

theorem inside_right (z : Boundary D E w) (hz : (index D E w z).1 ⊆ C) :
    ∃ e, ProfileFaceUnion.right w.f w.g e = z := by
  rcases ProfileFaceUnion.covered w.f w.g z with ⟨d, rfl⟩ | ⟨e, rfl⟩
  · obtain ⟨i, rfl⟩ := w.left_exhaustive d hz
    exact ⟨w.g i, ProfileFaceUnion.right_shared w.f w.g i⟩
  · exact ⟨e, rfl⟩

def enumeration : Boundary D E w ≃ Fin (Fintype.card (Boundary D E w)) :=
  ProfileBoundaryOrder.enumeration w.f w.g w.f_mono w.g_mono

variable (R : Finset (Finset ι)) (hR : Plan.IsPlan A R) (hD : D.plan ⊆ R) (hE : E.plan ⊆ R)

def scheme : CellScheme A where
  plan := R
  isPlan := hR
  card := Fintype.card (Boundary D E w)
  cell d := index D E w ((enumeration D E w).symm d)
  cell_mem d := by
    rcases ProfileFaceUnion.covered w.f w.g ((enumeration D E w).symm d) with ⟨c, hc⟩ | ⟨e, he⟩
    · rw [← hc]; obtain ⟨hm, hp, hcard⟩ := Plan.mem_gradedPlan.mp (D.cell_mem c)
      exact Plan.mem_gradedPlan.mpr ⟨hD hm, hp, hcard⟩
    · rw [← he, index_right]; obtain ⟨hm, hp, hcard⟩ := Plan.mem_gradedPlan.mp (E.cell_mem e)
      exact Plan.mem_gradedPlan.mpr ⟨hE hm, hp, hcard⟩

local notation "K" => scheme D E w R hR hD hE

def leftCell (d : Cell D) : Cell K := enumeration D E w (ProfileFaceUnion.left w.g d)
def rightCell (e : Cell E) : Cell K := enumeration D E w (ProfileFaceUnion.right w.f w.g e)

local notation "l" => leftCell D E w R hR hD hE
local notation "r" => rightCell D E w R hR hD hE

theorem left_index (d : Cell D) : (K).cell (l d) = D.cell d := by
  change index D E w ((enumeration D E w).symm (enumeration D E w _)) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem right_index (e : Cell E) : (K).cell (r e) = E.cell e := by
  change index D E w ((enumeration D E w).symm (enumeration D E w _)) = _
  rw [Equiv.symm_apply_apply, index_right]

theorem left_order : StrictMono l := ProfileBoundaryOrder.enumeration_left w.f w.g w.f_mono w.g_mono
theorem right_order : StrictMono r := ProfileBoundaryOrder.enumeration_right w.f w.g w.f_mono w.g_mono

theorem left_exhaustive (c : Cell K) (hc : (K).scope c ⊆ B) : ∃ d, l d = c := by
  obtain ⟨d, hd⟩ := inside_left D E w ((enumeration D E w).symm c) hc
  exact ⟨d, (congrArg (enumeration D E w) hd).trans ((enumeration D E w).apply_symm_apply c)⟩

theorem right_exhaustive (c : Cell K) (hc : (K).scope c ⊆ C) : ∃ e, r e = c := by
  obtain ⟨e, he⟩ := inside_right D E w ((enumeration D E w).symm c) hc
  exact ⟨e, (congrArg (enumeration D E w) he).trans ((enumeration D E w).apply_symm_apply c)⟩

theorem shared_cell (i : Fin k) : l (w.f i) = r (w.g i) :=
  congrArg (enumeration D E w) (ProfileFaceUnion.right_shared w.f w.g i).symm

theorem covered (c : Cell K) : (∃ d, l d = c) ∨ ∃ e, r e = c := by
  rcases ProfileFaceUnion.covered w.f w.g ((enumeration D E w).symm c) with ⟨d, hd⟩ | ⟨e, he⟩
  · exact Or.inl ⟨d, (congrArg (enumeration D E w) hd).trans ((enumeration D E w).apply_symm_apply c)⟩
  · exact Or.inr ⟨e, (congrArg (enumeration D E w) he).trans ((enumeration D E w).apply_symm_apply c)⟩

def leftBelow (d : Cell D) : D.below (D.cell d) ≃ (K).below ((K).cell (l d)) :=
  Equiv.ofBijective (fun e => ⟨l e.1, by rw [left_index, left_index]; exact e.2⟩)
    ⟨fun _ _ h => Subtype.ext ((left_order D E w R hR hD hE).injective (congrArg Subtype.val h)),
     fun e => by
       have he : GradedLe ((K).cell e.1) (D.cell d) := by rw [← left_index D E w R hR hD hE d]; exact e.2
       obtain ⟨f, hf⟩ := left_exhaustive D E w R hR hD hE e.1
         (he.1.trans (D.isPlan.subset_of_mem (D.scope_mem_plan d)))
       exact ⟨⟨f, by rwa [← hf, left_index] at he⟩, Subtype.ext hf⟩⟩

def rightBelow (d : Cell E) : E.below (E.cell d) ≃ (K).below ((K).cell (r d)) :=
  Equiv.ofBijective (fun e => ⟨r e.1, by rw [right_index, right_index]; exact e.2⟩)
    ⟨fun _ _ h => Subtype.ext ((right_order D E w R hR hD hE).injective (congrArg Subtype.val h)),
     fun e => by
       have he : GradedLe ((K).cell e.1) (E.cell d) := by rw [← right_index D E w R hR hD hE d]; exact e.2
       obtain ⟨f, hf⟩ := right_exhaustive D E w R hR hD hE e.1
         (he.1.trans (E.isPlan.subset_of_mem (E.scope_mem_plan d)))
       exact ⟨⟨f, by rwa [← hf, right_index] at he⟩, Subtype.ext hf⟩⟩

theorem complete_on_input (hDc : D.IsComplete) (hEc : E.IsComplete) {BJ : Finset ι × ℕ}
    (hBJ : BJ ∈ Plan.gradedPlan D.plan ∨ BJ ∈ Plan.gradedPlan E.plan) :
    ∃ c, (K).cell c = BJ := by
  rcases hBJ with hl | hr
  · obtain ⟨d, hd⟩ := hDc BJ hl; exact ⟨l d, (left_index D E w R hR hD hE d).trans hd⟩
  · obtain ⟨e, he⟩ := hEc BJ hr; exact ⟨r e, (right_index D E w R hR hD hE e).trans he⟩

variable (semD : Semantics D) (semE : Semantics E)

def Compatible : Prop := ∀ i j, total semD (w.f i) (w.f j) = total semE (w.g i) (w.g j)

theorem pushRow_shared (hc : Compatible D E w semD semE) (i : Fin k) :
    pushRow l semD (w.f i) = pushRow r semE (w.g i) := by
  funext z
  by_cases hz : GradedLe ((K).cell z) (D.cell (w.f i))
  · obtain ⟨d, hd⟩ := (leftBelow D E w R hR hD hE (w.f i)).surjective
      ⟨z, by rw [left_index]; exact hz⟩
    have he : l d.1 = z := congrArg Subtype.val hd
    have hdc : D.scope d.1 ⊆ C :=
      d.2.1.trans ((subset_of_eq (congrArg Prod.fst (w.shared i))).trans
        (E.isPlan.subset_of_mem (E.scope_mem_plan _)))
    obtain ⟨j, hj⟩ := w.left_exhaustive d.1 hdc
    rw [← he, ← hj, pushRow, (left_order D E w R hR hD hE).injective.extend_apply,
      shared_cell, pushRow, (right_order D E w R hR hD hE).injective.extend_apply]
    exact hc i j
  · rw [pushRow_outside l (left_order D E w R hR hD hE).injective (left_index D E w R hR hD hE) semD _ _ hz,
      pushRow_outside r (right_order D E w R hR hD hE).injective (right_index D E w R hR hD hE) semE _ _
        (by rwa [← w.shared])]

def table (c : Cell K) : Cell K → ExtOrd :=
  ProfileFaceUnion.paste w.g (pushRow l semD) (pushRow r semE) ((enumeration D E w).symm c)

theorem table_left (c d : Cell D) : table D E w R hR hD hE semD semE (l c) (l d) = total semD c d := by
  change ProfileFaceUnion.paste w.g (pushRow l semD) (pushRow r semE)
    ((enumeration D E w).symm (enumeration D E w (ProfileFaceUnion.left w.g c))) (l d) = _
  rw [Equiv.symm_apply_apply]; exact pushRow_at l (left_order D E w R hR hD hE).injective semD c d

theorem table_right (hc : Compatible D E w semD semE) (c d : Cell E) :
    table D E w R hR hD hE semD semE (r c) (r d) = total semE c d := by
  change ProfileFaceUnion.paste w.g (pushRow l semD) (pushRow r semE)
    ((enumeration D E w).symm (enumeration D E w (ProfileFaceUnion.right w.f w.g c))) (r d) = _
  rw [Equiv.symm_apply_apply, ProfileFaceUnion.paste_right w.f w.g (pushRow_shared D E w R hR hD hE semD semE hc)]
  exact pushRow_at r (right_order D E w R hR hD hE).injective semE c d

variable (hc : Compatible D E w semD semE)

def rows : Semantics K where
  E c d := table D E w R hR hD hE semD semE c d.1
  orderly c d := by
    rcases covered D E w R hR hD hE c with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨e, rfl⟩ := (leftBelow D E w R hR hD hE c).surjective d
      change table D E w R hR hD hE semD semE (l c) (l e.1) =
        extVisibilityReplace (table D E w R hR hD hE semD semE (l c) (l e.1))
          ((K).cell (l e.1)).2 ((K).cell (l e.1)).2
      rw [table_left, total_below, left_index]; exact semD.orderly c e
    · obtain ⟨e, rfl⟩ := (rightBelow D E w R hR hD hE c).surjective d
      change table D E w R hR hD hE semD semE (r c) (r e.1) =
        extVisibilityReplace (table D E w R hR hD hE semD semE (r c) (r e.1))
          ((K).cell (r e.1)).2 ((K).cell (r e.1)).2
      rw [table_right D E w R hR hD hE semD semE hc, total_below, right_index]; exact semE.orderly c e

local notation "sem" => rows D E w R hR hD hE semD semE hc

def leftFace : ExactSemanticFace semD sem where
  map := ⟨l, (left_order D E w R hR hD hE).injective⟩
  index := left_index D E w R hR hD hE
  exhaustive := left_exhaustive D E w R hR hD hE
  row c d := (table_left D E w R hR hD hE semD semE c d.1).trans (total_below semD c d)

def rightFace : ExactSemanticFace semE sem where
  map := ⟨r, (right_order D E w R hR hD hE).injective⟩
  index := right_index D E w R hR hD hE
  exhaustive := right_exhaustive D E w R hR hD hE
  row c d := (table_right D E w R hR hD hE semD semE hc c d.1).trans (total_below semE c d)

theorem consistent (hd : semD.IsConsistent) (he : semE.IsConsistent) : (sem).IsConsistent := fun c =>
  (covered D E w R hR hD hE c).elim
    (fun ⟨c, h⟩ => h ▸ (leftFace D E w R hR hD hE semD semE hc).consistent_at hd c)
    (fun ⟨c, h⟩ => h ▸ (rightFace D E w R hR hD hE semD semE hc).consistent_at he c)

theorem coded (hd : semD.IsCoded) (he : semE.IsCoded) : (sem).IsCoded := by
  intro c d; rcases covered D E w R hR hD hE c with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact (leftFace D E w R hR hD hE semD semE hc).coded_at hd c d
  · exact (rightFace D E w R hR hD hE semD semE hc).coded_at he c d

theorem respects_iff (p : Cell K → ExtOrd) : RespectsSemantics sem p ↔
    RespectsSemantics semD (p ∘ l) ∧ RespectsSemantics semE (p ∘ r) := by
  refine ⟨fun hp => ⟨(leftFace D E w R hR hD hE semD semE hc).restrict hp,
      (rightFace D E w R hR hD hE semD semE hc).restrict hp⟩, fun ⟨hpD, hpE⟩ => ⟨?_, ?_, ?_⟩⟩
  · intro c; rcases covered D E w R hR hD hE c with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · change p (l c) = extVisibilityReplace _ ((K).cell (l c)).2 ((K).cell (l c)).2
      rw [left_index]; exact hpD.orderly c
    · change p (r c) = extVisibilityReplace _ ((K).cell (r c)).2 ((K).cell (r c)).2
      rw [right_index]; exact hpE.orderly c
  · intro c; rcases covered D E w R hR hD hE c with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact (leftFace D E w R hR hD hE semD semE hc).locality_of_restrict hpD c
    · exact (rightFace D E w R hR hD hE semD semE hc).locality_of_restrict hpE c
  · intro c e hs hg; rcases covered D E w R hR hD hE e with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact (leftFace D E w R hR hD hE semD semE hc).availability_at hpD c e hs hg
    · exact (rightFace D E w R hR hD hE semD semE hc).availability_at hpE c e hs hg

def paste (p : Cell D → ExtOrd) (q : Cell E → ExtOrd) : Cell K → ExtOrd :=
  ProfileFaceUnion.paste w.g p q ∘ (enumeration D E w).symm

theorem paste_left (p : Cell D → ExtOrd) (q : Cell E → ExtOrd) (d : Cell D) :
    paste D E w R hR hD hE p q (l d) = p d := by
  change ProfileFaceUnion.paste w.g p q ((enumeration D E w).symm (enumeration D E w _)) = p d
  rw [Equiv.symm_apply_apply]; rfl

theorem paste_right (p : Cell D → ExtOrd) (q : Cell E → ExtOrd)
    (h : ∀ i, p (w.f i) = q (w.g i)) (e : Cell E) :
    paste D E w R hR hD hE p q (r e) = q e := by
  change ProfileFaceUnion.paste w.g p q ((enumeration D E w).symm (enumeration D E w _)) = q e
  rw [Equiv.symm_apply_apply]; exact ProfileFaceUnion.paste_right w.f w.g h e

end Assembly
end
end VaughtConjecture.Knight.OrderedFaceBoundary
