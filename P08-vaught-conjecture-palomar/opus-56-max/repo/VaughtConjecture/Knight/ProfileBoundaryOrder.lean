/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.ProfileFaceGluing
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Finset.Sort

/-! # Simultaneous ordering of arbitrary finite face inventories

Two increasing embeddings of a common finite inventory admit a common
ordered union. Shared occurrences are identified exactly once, private
occurrences remain distinct, and both entire old orders are preserved.
No inventory size or initial prefix is fixed.
-/

@[expose] public section

set_option autoImplicit false

namespace VaughtConjecture.Knight.ProfileBoundaryOrder

open ProfileFaceUnion

variable {c n m : ℕ}

def rank (f : Fin c ↪ Fin n) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun i => f i ≤ x).card

theorem rank_mono (f : Fin c ↪ Fin n) : Monotone (rank f) := by
  intro x y hxy
  apply Finset.card_le_card
  grind

theorem rank_lt_at_shared (f : Fin c ↪ Fin n) {x y}
    (hxy : x < y) (hy : y ∈ Set.range f) : rank f x < rank f y := by
  obtain ⟨i, rfl⟩ := hy
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨by grind, by
    intro he
    have hi : i ∈ Finset.univ.filter fun j => f j ≤ f i := by simp
    grind⟩

theorem rank_shared (f : Fin c ↪ Fin n) (g : Fin c ↪ Fin m)
    (hf : StrictMono f) (hg : StrictMono g) (i) :
    rank f (f i) = rank g (g i) := by
  unfold rank
  simp [Finset.mem_filter, Finset.mem_univ, true_and, hf.le_iff_le, hg.le_iff_le]

noncomputable def faceKey (f : Fin c ↪ Fin n) (tag : ℕ) (x : Fin n) : ℕ ×ₗ ℕ := by
  classical
  exact toLex (rank f x, if x ∈ Set.range f then 0 else tag + x.val)

theorem faceKey_strict (f : Fin c ↪ Fin n) {tag} (htag : 0 < tag) :
    StrictMono (faceKey f tag) := by
  classical
  intro x y hxy
  change toLex _ < toLex _
  rw [Prod.Lex.toLex_lt_toLex]
  by_cases hr : rank f x < rank f y
  · omega
  refine Or.inr ⟨le_antisymm (rank_mono f hxy.le) (le_of_not_gt hr), ?_⟩
  have hy := fun hy => hr (rank_lt_at_shared f hxy hy)
  grind

theorem faceKey_shared (f : Fin c ↪ Fin n) (g : Fin c ↪ Fin m)
    (hf : StrictMono f) (hg : StrictMono g) (i) :
    faceKey f 1 (f i) = faceKey g (n + 1) (g i) := by
  grind [faceKey, rank_shared]

theorem faceKey_overlap (f : Fin c ↪ Fin n) (g : Fin c ↪ Fin m)
    (hf : StrictMono f) (hg : StrictMono g) (x y) :
    faceKey f 1 x = faceKey g (n + 1) y ↔ ∃ i, f i = x ∧ g i = y := by
  classical
  constructor
  · intro h
    have ho := congrArg (fun k : ℕ ×ₗ ℕ => (ofLex k).2) h
    change (if x ∈ Set.range f then 0 else 1 + x.val) =
      if y ∈ Set.range g then 0 else n + 1 + y.val at ho
    by_cases hx : x ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨i, rfl, (faceKey_strict g (by omega)).injective ((faceKey_shared f g hf hg i).symm.trans h)⟩
    grind
  grind [faceKey_shared]

noncomputable def key (f : Fin c ↪ Fin n) (g : Fin c ↪ Fin m) :
    Carrier (X := Fin n) g → ℕ ×ₗ ℕ :=
  ProfileFaceUnion.paste g (faceKey f 1) (faceKey g (n + 1))

theorem key_right (f : Fin c ↪ Fin n) (g : Fin c ↪ Fin m)
    (hf : StrictMono f) (hg : StrictMono g) (y) :
    key f g (right f g y) = faceKey g (n + 1) y :=
  paste_right f g (faceKey_shared f g hf hg) y

theorem key_injective (f : Fin c ↪ Fin n) (g : Fin c ↪ Fin m)
    (hf : StrictMono f) (hg : StrictMono g) : Function.Injective (key f g) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg Sum.inl ((faceKey_strict f (by omega)).injective h)
  · obtain := (faceKey_overlap f g hf hg x y.val).mp h
    grind
  · obtain := (faceKey_overlap f g hf hg y x.val).mp h.symm
    grind
  exact congrArg Sum.inr (Subtype.ext
    ((faceKey_strict g (by omega)).injective h))

noncomputable instance (f : Fin c ↪ Fin n) (g : Fin c ↪ Fin m) :
    Fintype (Set.range (key f g)) := Fintype.ofFinite _

noncomputable def keyEquiv (f : Fin c ↪ Fin n) (g : Fin c ↪ Fin m)
    (hf : StrictMono f) (hg : StrictMono g) :
    Carrier (X := Fin n) g ≃ Set.range (key f g) :=
  Equiv.ofInjective _ (key_injective f g hf hg)

noncomputable def enumeration (f : Fin c ↪ Fin n) (g : Fin c ↪ Fin m)
    (hf : StrictMono f) (hg : StrictMono g) :
    Carrier (X := Fin n) g ≃ Fin (Fintype.card (Carrier (X := Fin n) g)) :=
  (keyEquiv f g hf hg).trans
    (Fintype.orderIsoFinOfCardEq _ (Fintype.card_congr (keyEquiv f g hf hg)).symm).symm.toEquiv

theorem enumeration_left (f : Fin c ↪ Fin n) (g : Fin c ↪ Fin m)
    (hf hg) :
    StrictMono fun x => enumeration f g hf hg (left g x) := by
  intro x y hxy
  apply (Fintype.orderIsoFinOfCardEq ..).symm.strictMono
  exact faceKey_strict f (by omega) hxy

theorem enumeration_right (f : Fin c ↪ Fin n) (g : Fin c ↪ Fin m)
    (hf hg) :
    StrictMono fun y => enumeration f g hf hg (right f g y) := by
  intro x y hxy
  apply (Fintype.orderIsoFinOfCardEq ..).symm.strictMono
  change key f g _ < key f g _
  rw [key_right f g hf hg, key_right f g hf hg]
  exact faceKey_strict g (by omega) hxy

end VaughtConjecture.Knight.ProfileBoundaryOrder
