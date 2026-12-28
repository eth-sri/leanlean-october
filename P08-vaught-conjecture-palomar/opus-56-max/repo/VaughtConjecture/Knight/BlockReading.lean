/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.BlockInterpolation

/-! # Reading blocks through bounded maps -/

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd SharpWitnessComposition

theorem limitPart_add_nat_of_limit {l : Ordinal.{0}} (hl : limitPart l = l) (n : ℕ) :
    limitPart (l + n) = l := by
  conv_lhs => rw [← hl]
  rw [limitPart_limitPart_add_nat, hl]

theorem finitePart_add_nat_of_limit {l : Ordinal.{0}} (hl : limitPart l = l) (n : ℕ) :
    finitePart (l + n) = n := by
  conv_lhs => rw [← hl]
  rw [finitePart_limitPart_add_nat]

/-- Below a larger limit, a limit plus any natural stays below. -/
theorem add_nat_lt_of_lt_limit {l l' : Ordinal.{0}} (hl : limitPart l = l)
    (hl' : limitPart l' = l') (h : l < l') (n : ℕ) : l + n < l' := by
  have h1 : limitPart l < limitPart l' := by rw [hl, hl']; exact h
  have h2 := limitPart_add_nat_le_of_lt h1 (n + 1)
  rw [hl, hl'] at h2
  refine lt_of_lt_of_le ?_ h2
  exact (add_lt_add_iff_left l).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n))

section Reading

variable {N : ℕ} {τ : ExtOrd → ExtOrd} (hτ : BoundedMap N τ)

include hτ in
/-- A source read to a proper value with offset below `N` has offset below `N`, the same. -/
theorem read_finitePart {s t} (h : τ (ofOrd s) = ofOrd t)
    (ht : finitePart t < N) : finitePart s < N ∧ finitePart s = finitePart t := by
  have key : ∀ i ≤ N, τ (extVisibilityReplace (ofOrd s) N i) = ofOrd (limitPart t + i) := by
    intro i hi
    rw [hτ.comm _ N i le_rfl hi, h, extVisibilityReplace_of_finitePart_lt ht]
  have hlt : finitePart s < N := by
    by_contra hge
    have h1 := key _ ht.le
    have h2 := key _ ht
    rw [extVisibilityReplace_of_le_finitePart (not_lt.mp hge)] at h1 h2
    rw [h1, ofOrd_inj] at h2
    have h3 := add_left_cancel h2
    grind [Nat.cast_injective]
  refine ⟨hlt, ?_⟩
  have h1 := key _ hlt.le
  grind [extVisibilityReplace_of_finitePart_lt, limitPart_add_finitePart, ofOrd_inj, finitePart_limitPart_add_nat]

include hτ in
/-- Two proper readings with offsets below `N` in different blocks come from different
strips, in the same order. -/
theorem strip_lt_of_read {s s' t t'} (h : τ (ofOrd s) = ofOrd t)
    (h' : τ (ofOrd s') = ofOrd t') (ht : finitePart t < N) (ht' : finitePart t' < N)
    (hlt : limitPart t < limitPart t') : limitPart s < limitPart s' := by
  rcases (limitPart_mono (show s < s' by
    by_contra hle
    have := hτ.mono (ofOrd_le_ofOrd.mpr (not_lt.mp hle))
    rw [h, h', ofOrd_le_ofOrd] at this
    exact absurd (limitPart_mono this) (not_le.mpr hlt)).le).lt_or_eq with hlt' | heq
  · assumption
  have hfs := (read_finitePart hτ h ht).1
  have hfs' := (read_finitePart hτ h' ht').1
  have k1 := hτ.comm (ofOrd s) N 0 le_rfl (Nat.zero_le _)
  have k2 := hτ.comm (ofOrd s') N 0 le_rfl (Nat.zero_le _)
  grind [extVisibilityReplace_of_finitePart_lt, Nat.cast_zero, ofOrd_inj]

include hτ in
/-- **Strip uniqueness**: two proper readings with offsets below `N` in the *same* block come
from the same strip.  Both sources sit on affine strips through offset `N`; if the strips
differed, the lower strip's `N`-endpoint would map at or below the upper strip's floor. -/
theorem strip_unique_of_read {s s' t t' : Ordinal.{0}} (h : τ (ofOrd s) = ofOrd t)
    (h' : τ (ofOrd s') = ofOrd t') (ht : finitePart t < N) (ht' : finitePart t' < N)
    (heq : limitPart t = limitPart t') : limitPart s = limitPart s' := by
  have key : ∀ (s t : Ordinal.{0}), τ (ofOrd s) = ofOrd t → finitePart t < N →
      ∀ i ≤ N, τ (ofOrd (limitPart s + i)) = ofOrd (limitPart t + i) := by
    intro s t h ht i hi
    have hfs := (read_finitePart hτ h ht).1
    have k := hτ.comm (ofOrd s) N i le_rfl hi
    grind [extVisibilityReplace_of_finitePart_lt]
  have hNpos : (0 : ℕ) < N := by omega
  -- one direction: a strictly lower strip is impossible
  have one : ∀ (s s' t t' : Ordinal.{0}), τ (ofOrd s) = ofOrd t → τ (ofOrd s') = ofOrd t' →
      finitePart t < N → finitePart t' < N → limitPart t = limitPart t' →
      ¬ limitPart s < limitPart s' := by
    intro s s' t t' h h' ht ht' heq hlt
    have h1 := key s t h ht N le_rfl
    have h2 := key s' t' h' ht' 0 (Nat.zero_le _)
    rw [Nat.cast_zero, add_zero, add_zero] at h2
    have hle : limitPart s + (N : Ordinal.{0}) < limitPart s' :=
      by simp_all [add_nat_lt_of_lt_limit, limitPart_idem]
    have hm := hτ.mono (ofOrd_le_ofOrd.mpr hle.le)
    simp_all
  rcases lt_trichotomy (limitPart s) (limitPart s') with hlt | heq' | hgt
  · exact absurd hlt (one s s' t t' h h' ht ht' heq)
  all_goals grind [absurd]

end Reading

end VaughtConjecture.Knight
