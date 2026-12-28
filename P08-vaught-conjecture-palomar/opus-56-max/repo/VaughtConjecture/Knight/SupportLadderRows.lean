/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LongGuardRows
public import VaughtConjecture.Knight.FiniteProfileControllers

/-! # Physical support ladders

The rung of height `t ≥ 2` puts ranks `t - 1` and `t` in the same
source block, at offsets one and two. Every rung is an actual row owner;
unused field ranks are not omitted. These are the ladder rows of
`newapproach4` / `newapproach5`, with their original odd-block encoding.

This module concerns the complete row table. Installation on mixed supports
and grade-two numerical receiving remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false

namespace VaughtConjecture.Knight.SupportLadderRows

open Transform Value ExtOrd FiniteProfileControllers

/-- The exact source code used by a rung, including its long diagonal. -/
noncomputable def source (t i : ℕ) : ExtOrd :=
  if t ≤ 1 then SlotControllerFamily.value (2 * min i t - 1)
  else LongGuardRows.source (2 * t - 3) (2 * min i t - 1)

theorem source_visible (t i) : SelfVis 1 (source t i) := by
  grind [source, SlotControllerFamily.value_visible, LongGuardRows.source_visible]

theorem source_coded (t i) : IsCodedLabel 1 (source t i) := by
  grind [source, SlotControllerFamily.value_coded, LongGuardRows.source_coded]

theorem source_le_iff (t i j) :
    source t i ≤ source t j ↔ min i t ≤ min j t := by
  grind [source, SlotControllerFamily.value_le_iff, LongGuardRows.source_le_iff]

theorem source_mono (t) : Monotone (source t) :=
  fun _ _ h => by grind [source_le_iff]

@[simp] theorem source_zero (t) : source t 0 = ⊥ := by
  simp [source, SlotControllerFamily.value]

theorem source_bot_iff (t i) : source t i = ⊥ ↔ min i t = 0 := by
  have h := source_le_iff t i 0
  simp_all

theorem source_floor_bot_iff (t i) :
    blockFloor (source t i) = ⊥ ↔ source t i = ⊥ := by
  unfold source LongGuardRows.source SlotControllerFamily.value
  split_ifs <;>
    simp [LongGuardRows.endpoint,
      blockFloor_ofOrd, SeparatedGradeOne.band]

/-- Adjacent actual rungs share the decisive short/long source block. -/
theorem predecessor_block {t} (ht : 2 ≤ t) :
    blockFloor (source t (t - 1)) = blockFloor (source t t) := by
  have h2 : 2 * min (t - 1) t - 1 = 2 * t - 3 := by omega
  grind [source, LongGuardRows.source, SlotControllerFamily.value, SeparatedGradeOne.band_floor, LongGuardRows.endpoint, blockFloor_ofOrd, limitPart_code]

/-- Positive visible tables have faithful locality at every rung. The
source-block test includes the long diagonal, not just bounded commutation. -/
theorem transforms_positive {Y} [Finite Y] (a : Y → ℕ) (t f) (hf : Monotone f) (h0 : f 0 = ⊥)
    (hv : ∀ i, SelfVis 1 (f i)) (hp : ∀ i, 0 < i → i ≤ t → f i ≠ ⊥) :
    TransformsTo (fun _ : Y => 1) (fun d => source t (a d))
      fun d => f (min (a d) t) := by
  apply LongGuardRows.transforms_of_visible_table
    (by grind [source_visible]) _
  · intro d e hde
    exact hf (by grind [source_le_iff])
  all_goals grind [source_bot_iff, source_floor_bot_iff]

theorem source_min (t i) : source t (min i t) = source t i := by
  simp [source]

variable {X Q : Type*} {H : ℕ} {profile : Q → X → ℕ}

/-- Every rank has a separate rung, even when no original field uses it.
Shadows are separate occurrences, including rank-zero shadows. -/
abbrev Point (H X Q) := Q × (Fin H ⊕ X)

def parent (v : Point H X Q) : Q := v.1

def ceiling (profile : Q → X → ℕ) (v : Point H X Q) : ℕ :=
  match v.2 with
  | .inl i => i.val + 1
  | .inr d => profile v.1 d

def rung (a : Q) (i : Fin H) : Point H X Q := (a, .inl i)
def shadow (a : Q) (d : X) : Point H X Q := (a, .inr d)
def leaf (hH : 0 < H) (a : Q) : Point H X Q := rung a ⟨H - 1, by omega⟩

noncomputable def index (profile : Q → X → ℕ) (a : Q) (v : Point H X Q) : ℕ :=
  min (cut H (profile a) (profile (parent v))) (ceiling profile v)

noncomputable def row (profile : Q → X → ℕ) (c v : Point H X Q) : ExtOrd :=
  source (ceiling profile c) (index profile (parent c) v)

noncomputable def image (profile : Q → X → ℕ) (a : Q) (f : ℕ → ExtOrd)
    (v : Point H X Q) : ExtOrd := f (index profile a v)

def Lawful (profile : Q → X → ℕ) (q : Point H X Q → ExtOrd) : Prop :=
  (∀ v, SelfVis 1 (q v)) ∧ ∀ c,
    TransformsTo (fun _ : Point H X Q => 1) (row profile c) fun v => min (q v) (q c)

theorem ceiling_le (hbound : ∀ a d, profile a d ≤ H) (v : Point H X Q) :
    ceiling profile v ≤ H := by
  rcases v with ⟨a, i | d⟩
  · exact i.isLt
  aesop

theorem index_le (a) (v : Point H X Q) : index profile a v ≤ H :=
  (min_le_left ..).trans (cut_le ..)

@[simp] theorem index_rung (a) (i : Fin H) :
    index profile a (rung a i) = i.val + 1 := by
  simp [index, rung, parent, ceiling, cut_refl,
    min_eq_right]

@[simp] theorem ceiling_leaf (hH : 0 < H) (a) :
    ceiling profile (leaf hH a) = H := by
  change H - 1 + 1 = H
  omega

@[simp] theorem index_leaf (hH : 0 < H) (a b) :
    index profile a (leaf hH b) = cut H (profile a) (profile b) := by
  rw [index, ceiling_leaf]
  exact min_eq_left (cut_le ..)

theorem index_diagonal (hbound : ∀ a d, profile a d ≤ H) (c : Point H X Q) :
    index profile (parent c) c = ceiling profile c := by
  grind [index, cut_refl, ceiling_le]

/-- Whole-coordinate agreement includes every unused rung and every shadow. -/
theorem index_agreement (a b) (v : Point H X Q) :
    min (index profile a v) (cut H (profile a) (profile b)) =
      min (index profile b v) (cut H (profile a) (profile b)) := by
  calc
    _ = min (min (cut H ..)
        _) (ceiling profile v) := by ac_rfl
    _ = min _ (ceiling profile v) := by rw [cross_agreement]
    _ = _ := by ac_rfl

theorem image_cap_eq (a) {f} (hf : Monotone f)
    (c v : Point H X Q) :
    min (image profile a f v) (image profile a f c) =
      f (min (index profile (parent c) v) (index profile a c)) := by
  rw [image, image, ← hf.map_min]
  grind [index, index_agreement]

variable [Finite X] [Finite Q]

/-- A positive ordered scalar table receives every physical rung at its own
cap, including all long diagonals and all unused ranks. -/
theorem image_lawful (a) (f) (hf : Monotone f) (h0 : f 0 = ⊥)
    (hv : ∀ i, SelfVis 1 (f i)) (hp : ∀ i, 0 < i → i ≤ H → f i ≠ ⊥) :
    Lawful (H := H) profile (image profile a f) := by
  refine ⟨by aesop, ?_⟩
  intro c
  have he := funext (image_cap_eq (profile := profile) a hf c)
  rw [he]
  let e := index profile a c
  have het : e ≤ ceiling profile c := min_le_right ..
  by_cases e = 0
  · have hzero : (fun v : Point H X Q => f (min (index profile (parent c) v) e)) =
        fun _ => ⊥ := by grind
    grind [TransformsTo.to_bot]
  · have ht := transforms_positive (index (H := H) profile (parent c)) (ceiling profile c)
        (fun i => f (min i e))
        (fun _ _ h => hf (by omega)) (by assumption)
        (by grind) (by grind [index_le])
    change TransformsTo _ (fun v => source _ (index profile _ v))
      (fun v => f (min _ e))
    simp_all

omit [Finite X] [Finite Q] in
theorem row_parent (hbound : ∀ a d, profile a d ≤ H) (hH : 0 < H)
    (c) :
    row profile c (leaf hH (parent c)) = row profile c c := by
  rw [row, row, index_leaf, cut_refl, index_diagonal hbound]
  have h := source_min (ceiling profile c) H
  grind [ceiling_le]

omit [Finite X] [Finite Q] in
/-- Locality at the auxiliary itself bounds it by its actual parent leaf. -/
theorem Lawful.le_parent {q} (hq : Lawful profile q)
    (hbound : ∀ a d, profile a d ≤ H) (hH : 0 < H) (c) :
    q c ≤ q (leaf hH (parent c)) := by
  obtain ⟨g, σ, _, _, _, _, _, hr⟩ := hq.2 c
  apply min_eq_right_iff.mp
  grind [row_parent]

omit [Finite X] [Finite Q] in
/-- An actual long rung forbids a zero predecessor and a positive diagonal.
No field need occupy either rank. -/
theorem Lawful.predecessor_bot {q} (hq : Lawful profile q)
    (a) {i} (hi : 0 < i) (hiH : i < H)
    (hz : q (rung a ⟨i - 1, by omega⟩) = ⊥) : q (rung a ⟨i, hiH⟩) = ⊥ := by
  let c : Point H X Q := rung a ⟨i, hiH⟩
  let d : Point H X Q := rung a ⟨i - 1, by omega⟩
  have hh := LongGuardRows.bottom_of_same_block (hq.2 c) (by
    change blockFloor (source _ (index profile a d)) =
      blockFloor (source _ (index profile a c))
    rw [index_rung, index_rung, show i - 1 + 1 = i by omega]
    exact predecessor_block (t := i + 1) (by omega)) (by grind)
  grind

omit [Finite X] in
/-- Extract a scalar chart from an actual maximal leaf of an arbitrary lawful
section. The leaf's faithful witness is used directly, including its long row. -/
theorem Lawful.exists_shape [Nonempty Q] {q : Point H X Q → ExtOrd}
    (hq : Lawful profile q) (hbound : ∀ a d, profile a d ≤ H) (hH : 0 < H) :
    ∃ a f, Monotone f ∧ f 0 = ⊥ ∧ (∀ i, SelfVis 1 (f i)) ∧
      ∀ v, q v = image profile a f v := by
  obtain ⟨a, ha⟩ := Finite.exists_max fun a : Q => q (leaf hH a)
  have hdom (v ) : q v ≤ q (leaf hH a) :=
    (hq.le_parent hbound hH v).trans (by grind)
  obtain ⟨g, σ, _, hg, h0, hm, h5, hr⟩ := hq.2 _
  let f := fun i => min (σ (source H i)) (g 1)
  exact ⟨a, f, fun _ _ h => min_le_min_right _ (hm (source_mono H h)), by grind [source_zero], by grind [source_visible], by
    intro v
    have h := hr v
    dsimp at h
    rw [min_eq_left (hdom v)] at h
    rwa [row, ceiling_leaf] at h⟩

/-- The full ladder excludes partial support erasure: every lawful section
is zero, or its serving chart is positive at every actual rung. -/
theorem lawful_iff_shape [Nonempty Q]
    (hbound : ∀ a d, profile a d ≤ H) (hH : 0 < H) (q : Point H X Q → ExtOrd) :
    Lawful profile q ↔ (∀ v, q v = ⊥) ∨
      ∃ a f, Monotone f ∧ f 0 = ⊥ ∧ (∀ i, SelfVis 1 (f i)) ∧
        (∀ i, 0 < i → i ≤ H → f i ≠ ⊥) ∧ ∀ v, q v = image profile a f v := by
  constructor
  · intro hq
    by_cases hzero : ∀ v, q v = ⊥
    · grind
    obtain ⟨a, f, hf, h0, hv, he⟩ := hq.exists_shape hbound hH
    have htop : f H ≠ ⊥ := by
      intro hz
      apply hzero
      intro v
      rw [he]
      exact le_bot_iff.mp ((hf (index_le a v)).trans_eq hz)
    have hstep (i ) (hi : 0 < i) (hiH : i < H) (hz : f i = ⊥) : f (i + 1) = ⊥ := by
      have hh := hq.predecessor_bot a hi hiH (by
        grind [image, index_rung])
      grind [image, index_rung]
    have hp (i ) (hi : 0 < i) (hiH : i ≤ H) : f i ≠ ⊥ := by
      intro hz
      have hall j : i ≤ j → j ≤ H → f j = ⊥ := by
        intro hij hjH
        induction j, hij using Nat.le_induction with
        | base => assumption
        | succ j hij ih => grind
      grind
    exact Or.inr ⟨a, f, hf, h0, hv, hp, he⟩
  · rintro (hz | ⟨a, f, hf, h0, hv, hp, he⟩)
    · rw [funext hz]
      exact ⟨by aesop, by simp [TransformsTo.to_bot]⟩
    rw [funext he]
    grind [image_lawful]

/-- Shadows remain distinct actual cells; the readout is their finite maximum. -/
noncomputable def readout (q : Point H X Q → ExtOrd) (d : X) : ExtOrd :=
  let _ := Fintype.ofFinite Q
  Finset.univ.sup fun a : Q => q (shadow a d)

omit [Finite X] in
theorem readout_image (hbound : ∀ a d, profile a d ≤ H) (a)
    {f} (hf : Monotone f) (d) :
    readout (image (H := H) profile a f) d = f (profile a d) := by
  classical
  let _ := Fintype.ofFinite Q
  apply le_antisymm
  · apply Finset.sup_le
    intro b _
    apply hf
    change min (cut H _ (profile b)) (profile b d) ≤ profile a d
    have h := agree_cut H (profile a) (profile b) d
    omega
  have h := Finset.le_sup (f := fun b : Q => image (H := H) profile a f (shadow b d))
      (Finset.mem_univ a)
  change f _ ≤
    Finset.univ.sup _
  grind [image, index, shadow, parent, ceiling, cut_refl]

omit [Finite X] [Finite Q] in
/-- Prefix repair preserves each real rung and shadow cap. Below the rank cut
only capped equality is required: a boundary half-orbit already above `γ`
need not keep its old uncapped reading. This theorem does not construct the
replacement profile or the scalar tables. -/
theorem cap_agreement (a b) {k}
    (hk : k ≤ cut H (profile a) (profile b)) (f g)
    (hf : Monotone f) (hg : Monotone g) {γ}
    (hγf : γ ≤ f k) (hγg : γ ≤ g k)
    (hfg : ∀ i, i < k → min (f i) γ = min (g i) γ) (v : Point H X Q) :
    min (image profile a f v) γ = min (image profile b g v) γ := by
  have he := congrArg (fun z => min z k) (index_agreement (profile := profile) a b v)
  change min (f _) γ = min (g _) γ
  by_cases index profile a v < k
  · grind
  rw [min_eq_right (hγf.trans (hf (by omega))), min_eq_right (hγg.trans (hg (by omega)))]

end VaughtConjecture.Knight.SupportLadderRows
