/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PositiveNormalization

/-! # Faithful composition on grade-short source rows

A monotone, bottom-preserving map commuting with replacements through grade `m`
can fail the bottom guard at higher grades. Flattening each source block after
offset `m` repairs that guard. It leaves every source of finite part at most `m`
literal. Consequently normalized witnesses compose on such source rows without
bottom reflection, although their literal function composite need not be faithful.

The source condition is stronger than `IsCodedLabel m`, which permits offset
`m + 1`. No unrestricted transitivity or closure for arbitrary coded rows is
asserted. Bottom and top are fixed by the source flattening.
-/

@[expose] public section

namespace VaughtConjecture.Knight.SharpWitnessComposition

open Transform Value ExtOrd

/-- Flatten the unused finite tail, without moving a source to another block. -/
noncomputable def trim (m : ℕ) : ExtOrd → ExtOrd
  | ⊥ => ⊥
  | some ⊤ => ⊤
  | some (some a) => ofOrd (limitPart a + min (finitePart a) m)

@[simp] theorem trim_ofOrd (m a) :
    trim m (ofOrd a) = ofOrd (limitPart a + min (finitePart a) m) := rfl

theorem trim_eq {m a} (ha : finitePart a ≤ m) :
    trim m (ofOrd a) = ofOrd a := by
  simp_all [decomposition]

theorem trim_mono (m) : Monotone (trim m) := by
  intro x y hxy
  rcases x.cases with rfl | rfl | ⟨a, rfl⟩
  · exact bot_le
  · grind
  rcases y.cases with rfl | rfl | ⟨b, rfl⟩
  · grind
  · exact le_top
  rw [trim_ofOrd, trim_ofOrd, ofOrd_le_ofOrd]
  rcases (limitPart_mono (ofOrd_le_ofOrd.mp hxy)).eq_or_lt with he | hl
  · simp_all [finitePart_le_of_le]
  exact ((add_lt_add_right (Ordinal.natCast_lt_omega0 _) _).le.trans
    (limitPart_add_omega0_le hl)).trans le_self_add

/-- Bounded replacements commute with source flattening. -/
theorem trim_evr (m x) {k i} (hk : k ≤ m) (hi : i ≤ k) :
    trim m (extVisibilityReplace x k i) = extVisibilityReplace (trim m x) k i := by
  rcases x.cases with rfl | rfl | ⟨a, rfl⟩
  · rfl
  · rfl
  grind [extVisibilityReplace_of_finitePart_lt, trim_ofOrd, finitePart_limitPart_add_nat, limitPart_limitPart_add_nat, extVisibilityReplace_of_le_finitePart]

/-- The weak data needed before repairing the higher-grade bottom guard. -/
structure BoundedMap (m) (f : ExtOrd → ExtOrd) : Prop where
  bot : f ⊥ = ⊥
  mono : Monotone f
  comm : ∀ x k i, k ≤ m → i ≤ k →
    f (extVisibilityReplace x k i) = extVisibilityReplace (f x) k i

namespace BoundedMap

variable {m : ℕ} {f : ExtOrd → ExtOrd} (hf : BoundedMap m f)

include hf

/-- If the repaired map kills one point of a block, it kills the entire block. -/
theorem trim_bot_block {a b} (hab : limitPart a = limitPart b)
    (ha : f (trim m (ofOrd a)) = ⊥) : f (trim m (ofOrd b)) = ⊥ := by
  by_cases m = 0
  · simp_all
  rw [← show extVisibilityReplace (ofOrd (limitPart a)) m (min (finitePart b) m) =
      trim m _ by
    grind [extVisibilityReplace_of_finitePart_lt, finitePart_limitPart, limitPart_idem, trim_ofOrd], hf.comm _ _ _ le_rfl (by omega), show f _ = ⊥ by
    apply le_bot_iff.mp
    exact (hf.mono (ofOrd_le_ofOrd.mpr le_self_add)).trans_eq ha,
    extVisibilityReplace_bot]

/-- The repaired function is a full faithful witness at every threshold. -/
theorem witness : Witness (gTop m) (f ∘ trim m) where
  anti := (witness_id m).anti
  vis := (witness_id m).vis
  bot := hf.bot
  mono := hf.mono.comp (trim_mono m)
  clause5 := by
    intro x k hact i hi
    change f _ =
      extVisibilityReplace (f _) k i
    by_cases hk : k ≤ m
    · rw [trim_evr m x hk hi, hf.comm _ _ _ hk hi]
    have hz : f (trim m x) = ⊥ := by
      grind [gTop_of_gt]
    rw [hz, extVisibilityReplace_bot]
    rcases x.cases with rfl | rfl | ⟨a, rfl⟩
    · assumption
    · assumption
    apply hf.trim_bot_block _ hz
    unfold visibilityReplace
    split_ifs
    · exact (limitPart_limitPart_add_nat ..).symm
    rfl

end BoundedMap

/-- Only the low source offsets are used; literal top is also harmless. -/
def Short (m : ℕ) (x : ExtOrd) : Prop :=
  x = ⊥ ∨ x = ⊤ ∨ ∃ a , x = ofOrd a ∧ finitePart a ≤ m

theorem trim_of_short {m x} (hx : Short m x) : trim m x = x := by
  rcases hx with rfl | rfl | ⟨a, rfl, ha⟩
  · rfl
  · rfl
  exact trim_eq ha

/-- The function composite has bounded commutation, even without bottom reflection. -/
theorem bounded_comp {m K σ ν}
    (hσ : Witness (gTop m) σ) (hν : Witness (gTop K) ν) (hmK : m ≤ K) :
    BoundedMap m (ν ∘ σ) where
  bot := by simp [Function.comp_apply, hσ.bot, hν.bot]
  mono := hν.mono.comp hσ.mono
  comm := by
    intro x k i hk hi
    simp_all
    rw [hσ.clause5 x k (by simp_all [gTop_of_le]) i hi,
      hν.clause5 _ k (by grind [gTop_of_le, le_top]) i hi]

/-- Repair the composite off the row. Every grade-short source is unchanged. -/
theorem comp_read {m K σ ν}
    (hσ : Witness (gTop m) σ) (hν : Witness (gTop K) ν) (hmK : m ≤ K) :
    ∃ τ : ExtOrd → ExtOrd, Witness (gTop m) τ ∧
      ∀ x, Short m x → τ x = ν (σ x) := by
  refine ⟨ν ∘ σ ∘ trim m, (bounded_comp hσ hν hmK).witness, ?_⟩
  grind [trim_of_short]

/-- A source-short controller locality survives any normalized outer shifter of
at least its grade. The witness is repaired, not the semantic source row. -/
theorem map_capped_locality
    {X grade} {E p : X → ExtOrd} {c K ν}
    (hmax : ∀ d, grade d ≤ grade c) (hcK : grade c ≤ K)
    (hshort : ∀ d, Short (grade c) (E d))
    (hvis : SelfVis (grade c) (p c))
    (hloc : TransformsTo grade E fun d => min (p d) (p c))
    (hν : Witness (gTop K) ν) :
    TransformsTo grade E fun d => min (ν (p d)) (ν (p c)) := by
  obtain ⟨σ, hσ, _, hread⟩ := exists_bounded_exact_capped_witness hmax hvis hloc
  obtain ⟨τ, hτ, hτread⟩ := comp_read hσ hν hcK
  apply hτ.transformsTo
  intro d
  rw [gTop_of_le (hmax d), min_top_right, hτread _ (hshort d), hread,
    hν.mono.map_min]

end VaughtConjecture.Knight.SharpWitnessComposition
