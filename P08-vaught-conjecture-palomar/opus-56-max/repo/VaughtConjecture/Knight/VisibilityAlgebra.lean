/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.Transform

/-! # Scalar visibility algebra

General visibility, order, and suppressor facts, independent of semantic
schemes, recoding inventories, model acquisition, and controller examples.
Extracted with the original names and proofs (up to lint-only edits) from
`Repair`, `CountedRecoding`, `CountedEncoding`, `RowCorrectness`, and
`WitnessSplice`, and `CoupledGradeTwoRetune`; those modules retain their
compatibility import surfaces.
-/

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd

/-- Self-visibility of a label at threshold `k`, spelled with `extVisibilityReplace`. -/
theorem limitPart_of_succLimit {α} (hα : Order.IsSuccLimit α) : limitPart α = α :=
  (limitPart_le α).antisymm (succLimit_le_limitPart hα le_rfl)
abbrev SelfVis (k : ℕ) (x : ExtOrd) : Prop := extVisibilityReplace x k k = x

theorem selfVis_mono {k k' x} (h : SelfVis k x) (hk : k' ≤ k) :
    SelfVis k' x :=
  extVisReplace_self_of_le h hk

theorem selfVis_min {k x y} (hx : SelfVis k x) (hy : SelfVis k y) :
    SelfVis k (min x y) := by
  grind

theorem selfVis_bot (k) : SelfVis k ⊥ := rfl

theorem SelfVis.mono {k k' x} (h : SelfVis k x) (hle : k' ≤ k) : SelfVis k' x :=
  selfVis_mono h hle

theorem evr_eq_self_of_selfVis {k x} (h : SelfVis k x) (i) :
    extVisibilityReplace x k i = x := by
  rcases x.cases with rfl | rfl | ⟨α, rfl⟩
  · simp
  · simp
  grind [extVisibilityReplace_ofOrd, visibilityReplace, ordinalReplace, finitePart_limitPart_add_nat]

theorem extVisibilityReplace_of_le_finitePart {α k} (h : k ≤ finitePart α)
    (i) :
    extVisibilityReplace (ofOrd α) k i = ofOrd α := by
  simp_all [visibilityReplace]

theorem extVisibilityReplace_of_finitePart_lt {α k} (h : finitePart α < k)
    (i) :
    extVisibilityReplace (ofOrd α) k i = ofOrd (limitPart α + i) := by
  rw [extVisibilityReplace_ofOrd, visibilityReplace, ite_eq_left h]; rfl

theorem limitPart_add_finitePart (α) : limitPart α + finitePart α = α :=
  decomposition α

/-- Visibility replacement at threshold `N` with offset `i ≤ N` does not push a label above a
self-visible-at-`N` bound it lies below. -/
theorem extVisibilityReplace_le_of_le_selfVis {x y N i} (hi : i ≤ N)
    (hy : extVisibilityReplace y N N = y) (hxy : x ≤ y) :
    extVisibilityReplace x N i ≤ y := by
  rcases x.cases with rfl | rfl | ⟨β, rfl⟩
  · simp
  all_goals grind [not_ofOrd_le_bot, le_top, extVisibilityReplace_ofOrd, ofOrd_le_ofOrd, extVisibilityReplace_self_iff, visReplace_le_of_le_selfVis]

/-- Between distinct limit parts there is room for a whole block. -/
theorem lt_limitPart_of_limitPart_lt {ξ α} (h : limitPart ξ < limitPart α) :
    ξ < limitPart α := by
  unfold limitPart at h ⊢
  refine lt_of_lt_of_le ?_ (show Ordinal.omega0 * (ξ / Ordinal.omega0 + 1) ≤ Ordinal.omega0 * (α / Ordinal.omega0) by simp_all)
  rw [mul_add_one]
  calc ξ = limitPart ξ + ↑(finitePart ξ) := (decomposition ξ).symm
    _ < limitPart ξ + Ordinal.omega0 :=
      by simp

/-! ## Visibility replacement is monotone -/

theorem visibilityReplace_mono {α β} (h : α ≤ β) {k i} (hi : i ≤ k) :
    visibilityReplace α k i ≤ visibilityReplace β k i := by
  unfold visibilityReplace
  split_ifs with ha hb hb
  · exact add_le_add (limitPart_mono h) le_rfl
  · calc limitPart α + i ≤ limitPart β + k :=
          by simp_all [add_le_add, limitPart_mono]
      _ ≤ limitPart β + finitePart β := by simp_all
      _ = β := decomposition β
  · exact le_trans (le_of_lt (lt_limitPart_of_limitPart_lt (by
      rcases lt_or_eq_of_le (limitPart_mono h) with hlt | heq
      · assumption
      have := by
        calc β = limitPart β + ↑(finitePart β) := (decomposition β).symm
          _ = limitPart α + ↑(finitePart β) := by grind
          _ < limitPart α + ↑(finitePart α) := add_lt_add_right
              (Nat.cast_lt.mpr (by omega)) _
          _ = α := decomposition α
      grind))) le_self_add
  assumption

theorem evr_mono {x y} (h : x ≤ y) {k i} (hi : i ≤ k) :
    extVisibilityReplace x k i ≤ extVisibilityReplace y k i := by
  rcases x.cases with rfl | rfl | ⟨α, rfl⟩
  · simp
  · grind
  rcases y.cases with rfl | rfl | ⟨β, rfl⟩
  all_goals simp_all [visibilityReplace_mono]

theorem extVisibilityReplace_max (x y) {k i} (hi : i ≤ k) :
    extVisibilityReplace (max x y) k i =
      max (extVisibilityReplace x k i) (extVisibilityReplace y k i) := by
  have hm : Monotone _ := fun a b h => evr_mono h hi
  exact hm.map_max

/-- A self-visible-at-`N` lower bound survives visibility replacement at threshold `N`. -/
theorem le_extVisibilityReplace_of_selfVis_le {x y N i}
    (hy : extVisibilityReplace y N N = y) (hyx : y ≤ x) : y ≤ extVisibilityReplace x N i := by
  rcases y.cases with rfl | rfl | ⟨δ, rfl⟩
  · simp
  · simp_all
  rcases x.cases with rfl | rfl | ⟨β, rfl⟩
  · assumption
  · assumption
  rw [extVisibilityReplace_ofOrd, ofOrd_le_ofOrd]
  rw [extVisibilityReplace_self_iff] at hy
  obtain ⟨δ', hδ, hN⟩ := (hy.resolve_left (ofOrd_ne_bot δ)).resolve_left (ofOrd_ne_top δ)
  rw [ofOrd_inj] at hδ; subst hδ
  have hβδ := ofOrd_le_ofOrd.mp hyx
  unfold visibilityReplace
  split_ifs with hfp
  · unfold ordinalReplace
    have hlp : limitPart δ < limitPart β := by
      by_contra hle
      push Not at hle
      have heq := le_antisymm hle (limitPart_mono hβδ)
      have hlt := by
        calc β = limitPart β + finitePart β := (decomposition β).symm
          _ = limitPart δ + finitePart β := by grind
          _ < limitPart δ + finitePart δ := (add_lt_add_iff_left _).mpr
                (Nat.cast_lt.mpr (by omega))
          _ = δ := decomposition δ
      grind
    have hδlt := by
      calc δ = limitPart δ + finitePart δ := (decomposition δ).symm
        _ < limitPart δ + Ordinal.omega0 :=
            by simp
        _ ≤ limitPart β := (by
      unfold limitPart at hlp ⊢
      calc Ordinal.omega0 * (δ / Ordinal.omega0) + Ordinal.omega0
          = Ordinal.omega0 * Order.succ _ := (Ordinal.mul_succ ..).symm
        _ ≤ Ordinal.omega0 * (β / Ordinal.omega0) := by
            simp_all)
        _ ≤ limitPart β + i := le_self_add
    grind
  assumption

/-- Visibility replacement of a nonbottom label is nonbottom. -/
theorem extVisibilityReplace_ne_bot {a} (ha : a ≠ ⊥) (k i) :
    extVisibilityReplace a k i ≠ ⊥ := by
  rcases a.cases with rfl | rfl | ⟨α, rfl⟩
  all_goals simp_all

/-- Visibility replacement above a `k`-visible ordinal cutoff stays strictly above it. -/
theorem evr_eq_bot_iff {a} (k i) : extVisibilityReplace a k i = ⊥ ↔ a = ⊥ :=
  by grind [extVisibilityReplace_ne_bot, extVisibilityReplace_bot]
theorem visReplace_gt_of_gt {ξ α k i} (hk : k ≤ finitePart ξ) (hα : ξ < α) :
    ξ < visibilityReplace α k i := by
  unfold visibilityReplace
  split_ifs with hfp
  · rcases lt_or_eq_of_le (limitPart_mono hα.le) with hlt | heq
    · exact lt_of_lt_of_le (lt_limitPart_of_limitPart_lt hlt) le_self_add
    have h3 := by
      calc α = limitPart α + ↑(finitePart α) := (decomposition α).symm
        _ = limitPart ξ + ↑(finitePart α) := by grind
        _ < limitPart ξ + ↑(finitePart ξ) := add_lt_add_right
            (Nat.cast_lt.mpr (by omega)) _
        _ = ξ := decomposition ξ
    grind
  assumption

end VaughtConjecture.Knight
