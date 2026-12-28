/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.VisibleOrderInterpolation
public import VaughtConjecture.Knight.SlotControllerFamily

/-! # Explicit grade-one long guards

At cut `i`, retain the separated short sources through rank `i` and collapse
all higher ranks to the long endpoint `ω * i + 2`. A monotone visible table
is a faithful target precisely when its two readings at this mixed source
block have the same bottom flag (provided both endpoints actually occur).

The sufficiency proof constructs a faithful witness at every threshold, not
just a bounded numerical map. This is the local guard used by the proposed
support compiler in `simplification-notes6/zero_implications.md`, Section 2.
It does not by itself install a support plan or prove lifting.
-/

@[expose] public section

set_option autoImplicit false

namespace VaughtConjecture.Knight.LongGuardRows

open Transform Value ExtOrd SharpWitnessComposition FullRowLifting

/-- A finite visible table with the exact source-block zero condition has a
faithful witness. Repeated source occurrences remain literal. -/
theorem transforms_of_visible_table {Y} [Finite Y] {E t}
    (hE : ∀ d, SelfVis 1 (E d)) (ht : ∀ d, SelfVis 1 (t d))
    (hord : ∀ d e, E d ≤ E e → t d ≤ t e)
    (hbot : ∀ d, E d = ⊥ → t d = ⊥)
    (hblock : ∀ d e, blockFloor (E d) = blockFloor (E e) → t d = ⊥ → t e = ⊥) :
    TransformsTo (fun _ : Y => 1) E t := by
  classical
  let _ := Fintype.ofFinite Y
  let s := Finset.univ.image E
  obtain ⟨τ, hτ, hread⟩ := (orderInterpolate_bounded hE ht).interpolate s (by
    intro x hx y hy hxy hz
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy
    rw [orderInterpolate_read hord hbot] at hz ⊢
    grind)
  apply hτ.transformsTo
  intro d
  rw [gTop_of_le le_rfl, min_top_right,
    hread _ (by grind),
    orderInterpolate_read hord hbot]

/-- Actual faithful locality, even with a nontrivial suppressor, prohibits
different bottom flags in one source block at a common grade. -/
theorem bottom_of_same_block {Y E t}
    (h : TransformsTo (fun _ : Y => 1) E t) {d e}
    (hb : blockFloor (E d) = blockFloor (E e)) (hd : t d = ⊥) : t e = ⊥ := by
  obtain ⟨g, σ, hg, hgv, h0, hm, h5, hr⟩ := h
  have hz : min (σ (E d)) (g 1) = ⊥ := by grind
  rcases min_eq_bot.mp hz with hz | hz
  · have he := witness_bot_of_same_block
      (⟨hg, hgv, h0, hm, h5⟩) hb hz
    grind
  grind

noncomputable def endpoint (i : ℕ) : ExtOrd :=
  ofOrd (Ordinal.omega0 * i + (2 : ℕ))

noncomputable def source (i k : ℕ) : ExtOrd :=
  if k ≤ i then SlotControllerFamily.value k else endpoint i

theorem endpoint_visible (i) : SelfVis 1 (endpoint i) := by
  grind [endpoint, selfVis_ofOrd_iff, finitePart_code]

theorem source_visible (i k) : SelfVis 1 (source i k) := by
  grind [source, SlotControllerFamily.value_visible, endpoint_visible]

theorem source_coded (i k) : IsCodedLabel 1 (source i k) := by
  unfold source
  split_ifs
  · exact SlotControllerFamily.value_coded k
  exact Or.inr (by aesop)

@[simp] theorem source_zero (i) : source i 0 = ⊥ := by
  rfl

theorem value_lt_endpoint {i k} (hk : k ≤ i) :
    SlotControllerFamily.value k < endpoint i := by
  by_cases h0 : k = 0
  · simp_all [SlotControllerFamily.value, endpoint]
  rw [SlotControllerFamily.value, ite_eq_right h0, SeparatedGradeOne.band, endpoint,
    ofOrd_lt_ofOrd]
  rcases lt_or_eq_of_le hk with hk | rfl
  · exact code_lt_code_of_lt (Nat.cast_lt.mpr hk) 1 2
  simp

theorem source_le_iff (i k l) :
    source i k ≤ source i l ↔ min k (i + 1) ≤ min l (i + 1) := by
  by_cases hk : k ≤ i <;> by_cases l ≤ i
  · grind [source, SlotControllerFamily.value_le_iff]
  · have hv := (value_lt_endpoint hk).le
    grind [source]
  all_goals grind [not_le_of_gt, value_lt_endpoint, source]

end VaughtConjecture.Knight.LongGuardRows
