/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PairedSlotDecoder
public import VaughtConjecture.Knight.SourceBlockLocalityTransport

/-! # Incoming lawfulness for paired point/orbit normalization

The finite paired encoding is extended to a monotone scalar map commuting with
replacement through the encoding grade. Affine rays handle low offsets; steps
strictly above a visible predecessor handle the remaining isolated points. A
nonbottom baseline makes the whole map bottom-reflecting, although an individual
point step need not have a block-closed bottom fibre.

The new map is constructed independently of the outgoing decoder. No inverse
transformation or transitivity of faithful transformations is used.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.PairedSlotIncoming
open Transform Value ExtOrd PairedSlotEncoding SharpWitnessComposition
noncomputable section

def after (a c x : ExtOrd) : ExtOrd := if a < x then c else ⊥

theorem after_bounded {j a c}
    (ha : SelfVis j a) (hc : SelfVis j c) : BoundedMap j (after a c) where
  bot := by rfl
  mono := by
    intro x y hxy
    grind [after, bot_le]
  comm := by
    intro x k i hk hi
    have he : a < extVisibilityReplace x k i ↔ a < x := by
      simpa using not_congr (replace_le_visible_cut_iff ha hk hi)
    grind [after, evr_eq_self_of_selfVis, selfVis_mono, extVisibilityReplace_bot]

theorem bounded_max {j f g}
    (hf : BoundedMap j f) (hg : BoundedMap j g) :
    BoundedMap j fun x => max (f x) (g x) where
  bot := by rw [hf.bot, hg.bot, max_self]
  mono := fun _ _ h => max_le_max (hf.mono h) (hg.mono h)
  comm := by
    intro x k i hk hi
    rw [hf.comm x k i hk hi, hg.comm x k i hk hi, extVisibilityReplace_max _ _ hi]

theorem bounded_sup {I j} (s : Finset I) (f : I → ExtOrd → ExtOrd)
    (hf : ∀ a ∈ s, BoundedMap j (f a)) : BoundedMap j fun x => s.sup fun a => f a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [boundedMap_of_witness, MixedGradeInterpolation.zero_witness]
  | insert =>
      simp_all [bounded_max]

def predecessor (a : Ordinal.{0}) : Ordinal.{0} := limitPart a + (finitePart a - 1 : )

theorem predecessor_lt {a} (ha : 0 < finitePart a) : predecessor a < a := by
  conv_rhs => rw [← limitPart_add_finitePart a]
  exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (by omega))

theorem le_predecessor_of_lt {a b} (ha : 0 < finitePart a)
    (hb : b < a) : b ≤ predecessor a := by
  rcases lt_or_eq_of_le (limitPart_mono hb.le) with hl | hl
  · exact (lt_limitPart_of_limitPart_lt hl).le.trans le_self_add
  have hf : finitePart b < finitePart a := by
    by_contra
    exact hb.not_ge (by grind [le_of_finitePart_le])
  rw [← limitPart_add_finitePart b, predecessor, hl]
  exact add_le_add_right (Nat.cast_le.mpr (by omega)) _

def piece (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : ExtOrd → ExtOrd :=
  if finitePart a ≤ j then
    FiniteOrbitEmbedding.ray j (limitPart a) (Ordinal.omega0 * block j S a)
  else after (ofOrd (predecessor a)) (encode j S a)

theorem piece_bounded (j S a) :
    BoundedMap j (piece j S a) := by
  unfold piece
  split_ifs with ha
  · exact boundedMap_of_witness
      (FiniteOrbitEmbedding.ray_step j (limitPart_mul_nat _)).normalizedWitness
  grind [after_bounded, selfVis_ofOrd_iff.mpr, predecessor, finitePart_limitPart_add_nat, encode_visible]

theorem offset_eq_min {j S a}
    (ha : a ∈ S) : offset j S a = min (finitePart a) j := by
  by_cases h : finitePart a < j
  · grind [offset, orbit_of_invisible]
  unfold offset
  split_ifs with ho
  · have he := le_antisymm ho.1 (not_lt.mp h)
    omega
  omega

theorem piece_at {j S a b}
    (ha : a ∈ S) (hb : b ∈ S) (hk : key j S a = key j S b) :
    piece j S a (ofOrd b) = encode j S b := by
  by_cases ho : Orbit j S a
  · have hob := (orbit_iff_of_key_eq ha hb hk).mp ho
    rw [piece, ite_eq_left ho.1, encode, offset, ite_eq_left hob, block_eq_of_key_eq ha hb hk, show limitPart a = limitPart b by
      grind [key]]
    simpa [limitPart_add_finitePart] using
      FiniteOrbitEmbedding.ray_at j
        (limitPart_idem b) hob.1
  have hob : ¬ Orbit j S b := by grind [orbit_iff_of_key_eq]
  have hab : a = b := by grind [key]
  subst b
  by_cases hf : finitePart a ≤ j
  · rw [piece, ite_eq_left hf, encode, offset_eq_min ha, min_eq_left hf]
    grind [limitPart_add_finitePart, FiniteOrbitEmbedding.ray_at, limitPart_idem]
  rw [piece, ite_eq_right hf, after, ite_eq_left
    (ofOrd_lt_ofOrd.mpr (by grind [predecessor_lt]))]

theorem piece_le (j S a x) :
    piece j S a x ≤ ofOrd (Ordinal.omega0 * block j S a + j) := by
  unfold piece
  split_ifs
  · simp [FiniteOrbitEmbedding.ray_le]
  unfold after
  split_ifs
  · exact ofOrd_le_ofOrd.mpr
      (by simp [offset_le])
  simp

theorem piece_before {j S a b}
    (hb : b ∈ S) (hk : key j S b < key j S a) : piece j S a (ofOrd b) = ⊥ := by
  have hba : b < a := by
    by_contra hn
    exact hk.not_ge (key_mono j S (not_lt.mp hn))
  unfold piece
  split_ifs with ha
  · grind [lt_of_le_of_ne, limitPart_mono, le_of_finitePart_le, Orbit, key, FiniteOrbitEmbedding.ray_ofOrd]
  exact ite_eq_right (not_lt.mpr
    (ofOrd_le_ofOrd.mpr (by grind [le_predecessor_of_lt])))

/-- A scalar encoder on every input, not only on the represented finite values. -/
def incoming (j : ℕ) (S : Finset Ordinal.{0}) (x : ExtOrd) : ExtOrd :=
  max (FiniteOrbitEmbedding.ray j 0 0 x) (S.sup fun a => piece j S a x)

theorem incoming_bounded (j S) :
    BoundedMap j (incoming j S) :=
  bounded_max (boundedMap_of_witness (FiniteOrbitEmbedding.ray_step j
    (limitPart_natCast 0)).normalizedWitness)
    (by simp [bounded_sup, piece_bounded])

theorem incoming_reflects_bottom (j S x)
    (hx : incoming j S x = ⊥) : x = ⊥ :=
  FiniteOrbitEmbedding.baseline_reflects_bottom j x
    (le_bot_iff.mp ((le_max_left ..).trans_eq hx))

theorem incoming_at {j S a} (ha : a ∈ S) :
    incoming j S (ofOrd a) = encode j S a := by
  apply le_antisymm
  · apply max_le
    · apply (FiniteOrbitEmbedding.ray_le j 0 0 _).trans
      apply ofOrd_le_ofOrd.mpr
      rw [zero_add]
      have hlow := by
        simpa using (code_add_lt_mul (show (0 : Ordinal.{0}) < block j S a by simp [block_pos]) j).le
      exact hlow.trans le_self_add
    apply Finset.sup_le
    intro b hb
    rcases lt_trichotomy (key j S b) (key j S a) with hk | hk | hk
    · apply (piece_le j S b _).trans
      exact ofOrd_le_ofOrd.mpr ((code_add_lt_mul
        (by simp_all [block_lt_of_key_lt]) j).le.trans le_self_add)
    all_goals simp_all [piece_at, piece_before]
  grind [piece_at, Finset.le_sup, incoming]

/-! ## Literal top and semantic transport -/

/-- Preserve literal top as well as all the finite represented values. -/
def encoder (j : ℕ) (S : Finset Ordinal.{0}) (x : ExtOrd) : ExtOrd :=
  if x = ⊤ then ⊤ else incoming j S x

theorem encoder_bounded (j S) :
    BoundedMap j (encoder j S) where
  bot := (incoming_bounded j S).bot
  mono := by
    intro x y hxy
    by_cases hy : y = ⊤
    · simp_all [encoder]
    simpa [encoder, ite_eq_right (show x ≠ ⊤ by grind), ite_eq_right hy] using
      (incoming_bounded j S).mono hxy
  comm := by
    intro x k i hk hi
    rcases x.cases with rfl | rfl | ⟨a, rfl⟩
    · simp [encoder, extVisibilityReplace_bot, bot_ne_top, ite_false,
        (incoming_bounded j S).bot]
    · rfl
    exact (incoming_bounded j S).comm _ k i hk hi

theorem encoder_reflects_bottom (j S x)
    (hx : encoder j S x = ⊥) : x = ⊥ := by
  grind [encoder, incoming_reflects_bottom]

/-- Bottom reflection supplies the clause-5 tail above the bounded commutation range. -/
theorem witness_of_bounded_reflecting {j f}
    (hf : BoundedMap j f) (hbot : ∀ x, f x = ⊥ → x = ⊥) : Witness (gTop j) f where
  anti := (witness_id j).anti
  vis := (witness_id j).vis
  bot := hf.bot
  mono := hf.mono
  clause5 := by
    intro x k hact i hi
    by_cases hk : k ≤ j
    · exact hf.comm x k i hk hi
    grind [gTop_of_gt, extVisibilityReplace_bot]

theorem encoder_witness (j S) :
    Witness (gTop j) (encoder j S) :=
  by grind [witness_of_bounded_reflecting, encoder_bounded, encoder_reflects_bottom]

theorem encoder_at {j S a} (ha : a ∈ S) :
    encoder j S (ofOrd a) = encode j S a := by
  simp_all [encoder, incoming_at]

section Profile
variable {X : Type*} [Fintype X]

theorem encoder_profile (j p) (d : X) :
    encoder j (values p) (p d) = PairedSlotEncoding.normalize j p d := by
  rcases ExtOrd.cases (p d) with hb | ht | ⟨a, ha⟩
  · simpa [PairedSlotEncoding.normalize, hb] using (encoder_bounded j _).bot
  · simp_all [encoder, PairedSlotEncoding.normalize]
  rw [normalize_ofOrd ha, ha]
  exact encoder_at (mem_values.mpr (by grind))

end Profile

end
end VaughtConjecture.Knight.PairedSlotIncoming
