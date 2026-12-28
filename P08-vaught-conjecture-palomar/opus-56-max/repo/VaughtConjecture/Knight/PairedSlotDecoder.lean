/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PairedSlotEncoding
public import VaughtConjecture.Knight.FiniteOrbitEmbedding
public import VaughtConjecture.Knight.RightFilledGap

/-! # Constructed right-filled decoder for the paired slots

One affine ray serves each hosted orbit and one constant step serves each point.
Their finite maximum reads the occupied slots literally. Before each next group,
a step beginning just past every preceding occupied block raises unused strips
to the greatest grid value below the next group's floor. A final step supplies
the chosen ceiling after the last group. These are genuine faithful witnesses:
clause 5 holds at every threshold, including the bottom-suppressor tail.

The resulting decoder is exact, bounded by any visible ceiling of the inventory,
and orbit-supported over the original boundary when that ceiling belongs to the
grid. It constructs the outgoing transformation of a normalized finite profile.
Bottom reflection is neither needed nor claimed. The initial-gap control shows
where right-filling improves on the occupied rays alone.

Still open: a bottom-reflecting incoming normalization witness, the decoder
comparison at the largest common source-grid cut, normalization idempotence,
and the coupled lawful-section producer. Thus this is not source-prefix
extension, semantic amalgamation, or a bountifulness theorem.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.PairedSlotDecoder
open Transform Value ExtOrd PairedSlotEncoding
noncomputable section

def piece (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : ExtOrd → ExtOrd := by
  classical
  exact if Orbit j S a then
    FiniteOrbitEmbedding.ray j (Ordinal.omega0 * block j S a) (limitPart a)
  else stepShifter (block j S a) ⊥ (ofOrd a)

theorem piece_witness {j S a}
    (ha : a ∈ S) : Witness (gTop j) (piece j S a) := by
  unfold piece
  split_ifs with ho
  · exact (FiniteOrbitEmbedding.ray_step j (limitPart_idem a)).normalizedWitness
  exact Witness.stepLimit j _ bot_le rfl
    (selfVis_ofOrd_iff.mpr (by grind [orbit_of_invisible]))

theorem piece_le (j S a x) :
    piece j S a x ≤ ofOrd (ceiling j S a) := by
  unfold piece ceiling
  split_ifs with ho
  · simp [FiniteOrbitEmbedding.ray_le]
  rcases x.cases with rfl | rfl | ⟨b, rfl⟩
  · exact bot_le
  · rfl
  change (if _ then _ else _) ≤ _
  aesop

theorem piece_at {j S a b}
    (ha : a ∈ S) (hb : b ∈ S) (hk : key j S a = key j S b) :
    piece j S a (encode j S b) = ofOrd b := by
  have ho := orbit_iff_of_key_eq ha hb hk
  by_cases hoa : Orbit j S a
  · have hob := ho.mp hoa
    simp [piece, ite_eq_left hoa, encode, offset, ite_eq_left hob, block_eq_of_key_eq ha hb hk]
    rw [FiniteOrbitEmbedding.ray_at j (limitPart_mul_nat _) hob.1, show limitPart a = limitPart b by
      grind [key],
      limitPart_add_finitePart]
  simp [piece, ite_eq_right hoa, show a = b by
    grind [key]]
  apply stepShifter_of_ge
  exact ofOrd_le_ofOrd.mpr le_self_add

theorem piece_before {j S a b}
    (ha : a ∈ S) (hk : key j S a < key j S b) :
    piece j S b (encode j S a) = ⊥ := by
  have hb := block_lt_of_key_lt ha hk
  unfold piece
  split_ifs
  all_goals simp_all [encode, FiniteOrbitEmbedding.ray_ofOrd, limitPart_mul_add, code_add_lt_mul, stepShifter_of_lt]

def occupied (j : ℕ) (S : Finset Ordinal.{0}) (x : ExtOrd) : ExtOrd :=
  S.sup fun a => piece j S a x

theorem occupied_witness (j S) :
    Witness (gTop j) (occupied j S) :=
  Witness.finset_sup (MixedGradeInterpolation.zero_witness j) S (by grind [piece_witness])

theorem occupied_encode {j S a}
    (ha : a ∈ S) : occupied j S (encode j S a) = ofOrd a := by
  apply le_antisymm
  · apply Finset.sup_le
    intro b hb
    rcases lt_trichotomy _ (key j S a) with hk | hk | hk
    · exact (piece_le j S b _).trans (ofOrd_le_ofOrd.mpr (ceiling_le_of_key_lt hk))
    all_goals simp_all [piece_at, piece_before]
  rw [← piece_at ha ha rfl]
  exact Finset.le_sup (f := fun b => piece j S b (encode j S a)) ha
/-- The first source block not occupied by an earlier group. -/
def gapStart (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : ℕ :=
  S.sup fun b => if key j S b < key j S a then block j S b + 1 else 0

theorem gapStart_le (j S a) :
    gapStart j S a ≤ block j S a := by
  apply Finset.sup_le
  intro b hb
  split_ifs with hk
  all_goals simp_all [block_lt_of_key_lt]

theorem block_lt_gapStart {j S a b}
    (ha : a ∈ S) (hk : key j S a < key j S b) :
    block j S a < gapStart j S b := by
  unfold gapStart
  aesop

def gap (j : ℕ) (S : Finset Ordinal.{0}) (G : Finset ExtOrd)
    (a : Ordinal.{0}) : ExtOrd → ExtOrd :=
  stepShifter (gapStart j S a) ⊥ (RightFilledGap.floor G (ofOrd (key j S a)))

theorem step_zero_le (n c x) : stepShifter n ⊥ c x ≤ c := by
  rcases x.cases with rfl | rfl | ⟨b, rfl⟩
  · exact bot_le
  · rfl
  change (if _ then _ else _) ≤ _
  aesop

theorem gap_witness {j S G}
    (hG : ∀ z ∈ G, SelfVis j z) (a) :
    Witness (gTop j) (gap j S G a) := by
  apply Witness.stepLimit j _ bot_le rfl
  grind [RightFilledGap.floor_eq_bot_or_mem, selfVis_bot]

theorem gap_encode_le {j S G a b} (ha : a ∈ S) :
    gap j S G b (encode j S a) ≤ ofOrd a := by
  by_cases hk : key j S b ≤ key j S a
  · exact (step_zero_le ..).trans ((RightFilledGap.floor_le ..).trans
      (ofOrd_le_ofOrd.mpr (by grind [key_le])))
  have hblock := block_lt_gapStart ha (not_le.mp hk)
  simp_all [gap, encode, stepShifter_of_lt, code_add_lt_mul]

def tailStart (j : ℕ) (S : Finset Ordinal.{0}) : ℕ := S.sup (block j S) + 1

/-- Occupied pieces, right-filled gaps, and the terminal ceiling. -/
def decode (j : ℕ) (S : Finset Ordinal.{0}) (G : Finset ExtOrd)
    (C x : ExtOrd) : ExtOrd :=
  max (occupied j S x)
    (max (S.sup fun a => gap j S G a x) (stepShifter (tailStart j S) ⊥ C x))

theorem decode_witness {j S G C}
    (hG : ∀ z ∈ G, SelfVis j z) (hC : SelfVis j C) :
    Witness (gTop j) (decode j S G C) :=
  (occupied_witness j S).max
    ((Witness.finset_sup (MixedGradeInterpolation.zero_witness j) S
      (by grind [gap_witness])).max
      (Witness.stepLimit j _ bot_le rfl hC))

theorem decode_encode {j S G C a} (ha : a ∈ S) : decode j S G C (encode j S a) = ofOrd a := by
  have htail : stepShifter (tailStart j S) ⊥ C (encode j S a) = ⊥ := by
    apply stepShifter_of_lt (ofOrd_ne_bot _)
    apply ofOrd_lt_ofOrd.mpr
    apply code_add_lt_mul
    exact Nat.cast_lt.mpr (Nat.lt_succ_of_le (by grind [Finset.le_sup]))
  simp_all [decode, occupied_encode, gap_encode_le]

theorem decode_gap_reaches {j S G C x h a}
    (ha : a ∈ S) (hh : h ∈ G) (hfloor : h ≤ ofOrd (key j S a))
    (hx : ofOrd (Ordinal.omega0 * gapStart j S a) ≤ x) :
    h ≤ decode j S G C x := by
  have hg : gap j S G a x = RightFilledGap.floor G _ :=
    stepShifter_of_ge hx
  calc h ≤ gap j S G a x := hg ▸ RightFilledGap.le_floor hh hfloor
    _ ≤ S.sup _ := by grind [Finset.le_sup]
    _ ≤ decode j S G C x := (le_max_left ..).trans (le_max_right ..)

theorem decode_tail {j S G C x} (hx : ofOrd (Ordinal.omega0 * tailStart j S) ≤ x) :
    C ≤ decode j S G C x := by
  grind [stepShifter_of_ge, decode]

theorem ceiling_eq_replace {j S a}
    (ha : a ∈ S) : ofOrd (ceiling j S a) = extVisibilityReplace (ofOrd a) j j := by
  by_cases hf : finitePart a < j
  · grind [ceiling, orbit_of_invisible, extVisibilityReplace_of_finitePart_lt]
  rw [extVisibilityReplace_of_le_finitePart (not_lt.mp hf)]
  unfold ceiling
  split_ifs with ho
  · have he := le_antisymm ho.1 (not_lt.mp hf)
    grind [limitPart_add_finitePart]
  rfl

theorem decode_le {j S G C}
    (hC : SelfVis j C) (hS : ∀ a ∈ S, ofOrd a ≤ C) (x) :
    decode j S G C x ≤ C := by
  apply max_le
  · apply Finset.sup_le
    grind [piece_le, ceiling_eq_replace, extVisibilityReplace_le_of_le_selfVis]
  apply max_le
  · apply Finset.sup_le
    intro a ha
    exact (step_zero_le ..).trans ((RightFilledGap.floor_le ..).trans
      ((ofOrd_le_ofOrd.mpr (key_le j S a)).trans (by grind)))
  simp [step_zero_le]

section Profile
variable {X : Type*} [Fintype X]

theorem decode_normalize {j p G C}
    (hG : ∀ z ∈ G, SelfVis j z) (hC : SelfVis j C)
    (hp : ∀ d, p d ≠ ⊤) (d : X) :
    decode j (values p) G C (PairedSlotEncoding.normalize j p d) = p d := by
  rcases ExtOrd.cases (p d) with hb | ht | ⟨a, ha⟩
  · simp [PairedSlotEncoding.normalize, hb]
    exact (decode_witness hG hC).bot
  · grind
  rw [normalize_ofOrd ha, ha]
  exact decode_encode (mem_values.mpr (by grind))

omit [Fintype X] in
private theorem supported_max {K G} {p : X → ExtOrd} {a b}
    (ha : OrbitPrefixSupport.Supported K G p a)
    (hb : OrbitPrefixSupport.Supported K G p b) :
    OrbitPrefixSupport.Supported K G p (max a b) := by
  grind

omit [Fintype X] in
private theorem supported_sup {I} (s : Finset I) {K G}
    {p : X → ExtOrd} {f}
    (hf : ∀ a ∈ s, OrbitPrefixSupport.Supported K G p (f a)) :
    OrbitPrefixSupport.Supported K G p (s.sup f) := by
  classical
  apply Finset.sup_induction
  · exact Or.inl rfl
  all_goals grind

omit [Fintype X] in
private theorem supported_boundary {K G p} (d : X) :
    OrbitPrefixSupport.Supported K G p (p d) := by
  rcases ExtOrd.cases _ with hb | ht | ⟨a, ha⟩
  · exact Or.inl hb
  · exact Or.inr (Or.inr ⟨d, K, le_rfl, by simp_all⟩)
  by_cases hk : finitePart a < K
  · exact Or.inr (Or.inr ⟨d, finitePart a, hk.le, by
      grind [extVisibilityReplace_of_finitePart_lt, limitPart_add_finitePart]⟩)
  exact Or.inr (Or.inr ⟨d, K, le_rfl, by
    grind [extVisibilityReplace_of_le_finitePart]⟩)

theorem piece_supported {j K} {p : X → ExtOrd} {G}
    (hj : j ≤ K) {a} (ha : a ∈ values p) (x) :
    OrbitPrefixSupport.Supported K G p (piece j (values p) a x) := by
  unfold piece
  split_ifs with ho
  · obtain ⟨b, hb, hbj, hba⟩ := ho.2
    obtain ⟨d, hd⟩ := mem_values.mp hb
    have hs (i ) (hi : i ≤ j) :
        OrbitPrefixSupport.Supported K G p (ofOrd (limitPart a + i)) :=
      Or.inr (Or.inr ⟨d, i, hi.trans hj, by
        grind [extVisibilityReplace_of_finitePart_lt]⟩)
    rcases x.cases with rfl | rfl | ⟨b, rfl⟩
    · exact Or.inl rfl
    · aesop
    rw [FiniteOrbitEmbedding.ray_ofOrd]
    split_ifs
    · exact Or.inl rfl
    all_goals grind
  obtain ⟨d, hd⟩ := mem_values.mp ha
  have hs : OrbitPrefixSupport.Supported K G p (ofOrd a) := hd ▸ supported_boundary d
  rcases x.cases with rfl | rfl | ⟨b, rfl⟩
  · exact Or.inl rfl
  · assumption
  change OrbitPrefixSupport.Supported K G p (if _ then _ else _)
  split_ifs <;> first | exact Or.inl rfl | assumption

/-- Every output, not only the represented boundary values, has orbit support. -/
theorem decode_supported {j K} {p : X → ExtOrd} {G : Finset ExtOrd} {C}
    (hj : j ≤ K) (hC : C ∈ G) (x) :
    OrbitPrefixSupport.Supported K G p (decode j (values p) G C x) := by
  apply supported_max
  · exact supported_sup _ (by grind [piece_supported])
  apply supported_max
  · apply supported_sup
    intro a _
    have hs : OrbitPrefixSupport.Supported K G p
        (RightFilledGap.floor G (ofOrd (key j (values p) a))) := by
      rcases RightFilledGap.floor_eq_bot_or_mem G _ with hb | hm
      · exact Or.inl hb
      exact Or.inr (Or.inl hm)
    rcases x.cases with rfl | rfl | ⟨b, rfl⟩
    · exact Or.inl rfl
    · assumption
    change OrbitPrefixSupport.Supported K G p (if _ then _ else _)
    split_ifs <;> first | exact Or.inl rfl | assumption
  rcases x.cases with rfl | rfl | ⟨b, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hC)
  change OrbitPrefixSupport.Supported K _ p (if _ then _ else _)
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inl hC)

end Profile

end
end VaughtConjecture.Knight.PairedSlotDecoder
