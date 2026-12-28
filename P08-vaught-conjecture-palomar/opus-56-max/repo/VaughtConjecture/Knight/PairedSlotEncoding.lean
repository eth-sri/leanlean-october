/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.BlockInterpolation
public import VaughtConjecture.Knight.VisibilityAlgebra
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! # Paired point/orbit slots and literal lower-prefix stability

An orbit is hosted only when the inventory contains an occurrence invisible at
the encoding grade. Its endpoint shares the orbit; an unhosted visible value is
a point. Rank r receives the odd point block 2r+1 or even orbit block 2r+2.

The encoding is constructed, injective and strictly monotone on the inventory.
It uses at most twice as many blocks as there are boundary occurrences. Capped
agreement at a visible ordinal cut preserves every group, rank and code below
the cut, including a group's invisible companions. No agreement of normalized
profiles at their largest common source cut is assumed or proved here.

This module proves scalar coding facts, not semantic respect of normalization.
Literal top is left top by normalize, and excluded explicitly from its finite
alphabet theorem. The coupled construction's bounded profiles have no top.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.PairedSlotEncoding
open Transform Value ExtOrd
noncomputable section
def Orbit (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : Prop :=
  finitePart a ≤ j ∧ ∃ b ∈ S, finitePart b < j ∧ limitPart b = limitPart a
def key (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if Orbit j S a then limitPart a else a
def keys (j : ℕ) (S : Finset Ordinal.{0}) : Finset Ordinal.{0} := S.image (key j S)
def rank (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : ℕ :=
  ((keys j S).filter fun b => b < key j S a).card

theorem key_le (j S a) : key j S a ≤ a := by
  grind [key, limitPart_le]

theorem orbit_of_invisible {j S a}
    (ha : a ∈ S) (h : finitePart a < j) : Orbit j S a :=
  ⟨h.le, a, ha, h, rfl⟩

theorem invisible_lt_cut {j a h}
    (ha : finitePart a < j) (hh : j ≤ finitePart h) (hl : limitPart a < h) : a < h := by
  by_contra hn
  have := finitePart_le_of_le_of_limitPart_eq (not_lt.mp hn) (by
    grind [le_antisymm, limitPart_mono, limitPart_add_nat_le_of_lt, limitPart_add_finitePart, not_lt_of_ge])
  omega

theorem orbit_congr_below {j S T a h}
    (hh : j ≤ finitePart h)
    (heq : ∀ b, b < h → (b ∈ S ↔ b ∈ T))
    (ha : limitPart a < h) : Orbit j S a ↔ Orbit j T a := by
  constructor
  · rintro ⟨hfp, b, hb, hbj, hba⟩
    exact ⟨hfp, b, by grind [invisible_lt_cut], hbj, hba⟩
  rintro ⟨hfp, b, hb, hbj, hba⟩
  exact ⟨hfp, b, by grind [invisible_lt_cut], hbj, hba⟩

theorem key_congr_below {j S T a h}
    (hh : j ≤ finitePart h)
    (heq : ∀ b, b < h → (b ∈ S ↔ b ∈ T)) (ha : a < h) :
    key j S a = key j T a := by
  grind [orbit_congr_below, limitPart_le, key]

theorem orbit_witness_key {j S a}
    (ha : Orbit j S a) :
    ∃ b ∈ S, finitePart b < j ∧ key j S b = key j S a := by
  obtain := ha.2
  grind [key, orbit_of_invisible]
theorem exists_low_key {j S a h}
    (hh : j ≤ finitePart h) (ha : a ∈ S) (hk : key j S a < h) :
    ∃ b ∈ S, b < h ∧ key j S b = key j S a := by
  grind [Orbit, key, invisible_lt_cut]

theorem keys_prefix {j S T h}
    (hh : j ≤ finitePart h) (heq : ∀ b, b < h → (b ∈ S ↔ b ∈ T)) :
    (keys j S).filter (· < h) = (keys j T).filter (· < h) := by
  have transfer (S T )
      (heq : ∀ b, b < h → (b ∈ S ↔ b ∈ T)) :
      ∀ x ∈ keys j S, x < h → x ∈ keys j T := by
    intro x hx hxh
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain := exists_low_key hh ha hxh
    exact Finset.mem_image.mpr (by grind [key_congr_below])
  grind

theorem rank_congr_below {j S T a h}
    (hh : j ≤ finitePart h) (heq : ∀ b, b < h → (b ∈ S ↔ b ∈ T)) (ha : a < h) :
    rank j S a = rank j T a := by
  have hk := key_congr_below hh heq ha
  have hfilter : (keys j S).filter fun b => b < key j S a =
      (keys j T).filter fun b => b < key j S a := by
    ext b
    by_cases hb : b < key j S a
    · have hbh := hb.trans ((key_le j S a).trans_lt ha)
      have hm := Finset.ext_iff.mp (keys_prefix hh heq) b
      grind
    grind
  simp_all [rank]

def block (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : ℕ := by
  classical
  exact 2 * rank j S a + if Orbit j S a then 2 else 1
def offset (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : ℕ := by
  classical
  exact if Orbit j S a then finitePart a else j
def encode (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : ExtOrd :=
  ofOrd (Ordinal.omega0 * block j S a + offset j S a)

theorem offset_le (j S a) :
    offset j S a ≤ j := by
  unfold offset
  split_ifs with ho
  · exact ho.1
  rfl

theorem block_pos (j S a) :
    0 < block j S a := by
  unfold block
  grind

theorem encode_congr_below {j S T a h}
    (hh : j ≤ finitePart h) (heq : ∀ b, b < h → (b ∈ S ↔ b ∈ T)) (ha : a < h) :
    encode j S a = encode j T a := by
  grind [rank_congr_below, orbit_congr_below, limitPart_le, encode, block, offset]

theorem rank_lt_of_key_lt {j S a b}
    (ha : a ∈ S) (hab : key j S a < key j S b) : rank j S a < rank j S b := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_of_subset
    (by grind) |>.mpr
  refine ⟨key j S a, Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ ha, hab⟩, ?_⟩
  simp

theorem rank_lt_card {j S a}
    (ha : a ∈ S) : rank j S a < S.card := by
  apply lt_of_lt_of_le (b := (keys j S).card) _ Finset.card_image_le
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset (by simp)).mpr ⟨key j S a, Finset.mem_image_of_mem _ ha, by simp⟩

theorem encode_mem_sharp {j S a}
    (ha : a ∈ S) : encode j S a ∈ codedAlphabet (2 * S.card) j := by
  have hr := rank_lt_card (j := j) ha
  exact mem_codedAlphabet_iff.mpr (Or.inr
    ⟨block j S a, offset j S a, by
    unfold block
    grind, by grind [offset_le], rfl⟩)

theorem encode_visible {j k S a}
    (hk : k ≤ j) (ha : k ≤ finitePart a) : SelfVis k (encode j S a) := by
  grind [encode, selfVis_ofOrd_iff, finitePart_mul_add, offset]

theorem key_mono (j S) :
    Monotone (key j S) := by
  intro a b hab
  by_cases hb : Orbit j S b
  · by_cases ha : Orbit j S a
    · grind [key, limitPart_mono]
    have hl := by
      apply lt_of_le_of_ne (limitPart_mono hab)
      intro he
      exact ha ⟨(finitePart_le_of_le_of_limitPart_eq hab he).trans hb.1, by
        obtain := hb.2
        grind⟩
    grind [limitPart_add_nat_le_of_lt, limitPart_add_finitePart, key]
  grind [key, key_le]

theorem encode_strictMonoOn (j S) :
    StrictMonoOn (encode j S) S := by
  intro a ha b hb hab
  rcases lt_or_eq_of_le (key_mono j S hab.le) with hkey | hkey
  · have hr := rank_lt_of_key_lt ha hkey
    apply ofOrd_lt_ofOrd.mpr
    exact (code_add_lt_mul (Nat.cast_lt.mpr (by
      unfold block
      grind)) _).trans_le le_self_add
  by_cases hoa : Orbit j S a <;> by_cases hob : Orbit j S b
  · have hr : rank j S a = rank j S b := by simp_all [rank]
    simp [key, ite_eq_left, ite_eq_left] at hkey
    have hfp : finitePart a < finitePart b := by
      grind [not_lt_of_ge, le_of_finitePart_le]
    apply ofOrd_lt_ofOrd.mpr
    simp_all [block, offset]
  · have hj := by obtain := hoa.2; omega
    grind [key, finitePart_limitPart, orbit_of_invisible]
  · have hj := by obtain := hob.2; omega
    grind [key, finitePart_limitPart, orbit_of_invisible]
  grind [key]

theorem orbit_iff_of_key_eq {j S a b}
    (ha : a ∈ S) (hb : b ∈ S) (hk : key j S a = key j S b) :
    Orbit j S a ↔ Orbit j S b := by
  grind [key, Orbit, finitePart_limitPart]

theorem block_eq_of_key_eq {j S a b}
    (ha : a ∈ S) (hb : b ∈ S) (hk : key j S a = key j S b) :
    block j S a = block j S b := by
  have hr : rank j S a = rank j S b := by simp_all [rank]
  grind [orbit_iff_of_key_eq, block]

theorem block_lt_of_key_lt {j S a b}
    (ha : a ∈ S) (hk : key j S a < key j S b) : block j S a < block j S b := by
  have hr := rank_lt_of_key_lt ha hk
  unfold block
  grind

def ceiling (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if Orbit j S a then limitPart a + j else a

theorem ceiling_le_of_key_lt {j S a b}
    (hk : key j S a < key j S b) : ceiling j S a ≤ b := by
  have hab : a < b := by
    by_contra hn
    exact not_lt_of_ge (key_mono j S (not_lt.mp hn)) hk
  by_cases ha : Orbit j S a
  · have hl := limitPart_mono hab.le
    rcases lt_or_eq_of_le hl with hl | hl
    · simpa [ceiling, ite_eq_left ha] using
        (limitPart_add_nat_le_of_lt hl j).trans (limitPart_le b)
    simp [ceiling, ite_eq_left ha, hl]
    calc limitPart b + j ≤ limitPart b + finitePart b :=
          add_le_add_right (Nat.cast_le.mpr (by grind [Orbit, key])) _
      _ = b := limitPart_add_finitePart b
  grind [ceiling]

def ordValues : ExtOrd → Finset Ordinal.{0}
  | ⊥ => ∅
  | some ⊤ => ∅
  | some (some a) => {a}

theorem mem_ordValues {x a} :
    a ∈ ordValues x ↔ x = ofOrd a := by
  rcases x.cases with rfl | rfl | ⟨b, rfl⟩
  · simp [ordValues, ofOrd]
  · simp [ordValues, ofOrd]
  change a ∈ {b} ↔ ofOrd b = ofOrd a
  aesop

section Profile
variable {X : Type*} [Fintype X]

def values (p : X → ExtOrd) : Finset Ordinal.{0} :=
  Finset.univ.biUnion fun d => ordValues (p d)

theorem mem_values {p : X → ExtOrd} {a} :
    a ∈ values p ↔ ∃ d, p d = ofOrd a := by
  simp [values, mem_ordValues]

theorem values_card_le (p : X → ExtOrd) : (values p).card ≤ Fintype.card X := by
  calc
    _ ≤ ∑ d , (ordValues _).card := Finset.card_biUnion_le
    _ ≤ ∑ _d , 1 := by
      apply Finset.sum_le_sum
      intro d _
      rcases ExtOrd.cases (p d) with h | h | ⟨a, h⟩ <;> simp [h, ordValues, ofOrd]
    _ = _ := by simp

theorem eq_of_cap_eq_lt {x y h : ExtOrd} (he : min x h = min y h) (hx : x < h) :
    x = y := by
  have hy : y < h := by
    by_contra hn
    rw [min_eq_left hx.le, min_eq_right (not_lt.mp hn)] at he
    exact hx.ne he
  simpa only [min_eq_left hx.le, min_eq_left hy.le] using he

theorem values_prefix {p q : X → ExtOrd} {h}
    (hpq : ∀ d, min (p d) (ofOrd h) = min (q d) (ofOrd h)) :
    ∀ a, a < h → (a ∈ values p ↔ a ∈ values q) := by
  intro a ha
  rw [mem_values, mem_values]
  constructor
  · rintro ⟨d, hd⟩
    have he := eq_of_cap_eq_lt (hpq d) (by simp_all)
    grind
  rintro ⟨d, hd⟩
  have he := eq_of_cap_eq_lt (hpq d).symm (by simp_all)
  grind

def normalize (j : ℕ) (p : X → ExtOrd) (d : X) : ExtOrd :=
  match p d with
  | ⊥ => ⊥
  | some ⊤ => ⊤
  | some (some a) => encode j (values p) a

theorem normalize_ofOrd {j p} {d : X} {a}
    (hd : p d = ofOrd a) : normalize j p d = encode j (values p) a := by
  simp_all [normalize, ofOrd]

theorem normalize_bot_iff (j p) (d : X) :
    normalize j p d = ⊥ ↔ p d = ⊥ := by
  rcases ExtOrd.cases (p d) with hd | hd | ⟨a, hd⟩
  · simp_all [normalize]
  · simp_all [normalize]
  rw [normalize_ofOrd hd]
  exact iff_of_false (ofOrd_ne_bot _) (by simp_all)

theorem normalize_mem (j p) (d : X) (hd : p d ≠ ⊤) :
    normalize j p d ∈ codedAlphabet (2 * Fintype.card X) j := by
  rcases ExtOrd.cases (p d) with hb | ht | ⟨a, ha⟩
  · simp [normalize, hb]
    exact mem_codedAlphabet_iff.mpr (Or.inl rfl)
  · grind
  rw [normalize_ofOrd ha]
  obtain hb | ⟨b, i, hb, hi, he⟩ := mem_codedAlphabet_iff.mp
    (encode_mem_sharp (mem_values.mpr ⟨d, ha⟩))
  · exact mem_codedAlphabet_iff.mpr (Or.inl hb)
  exact mem_codedAlphabet_iff.mpr (by grind [values_card_le])

theorem normalize_prefix {j p q h}
    (hh : j ≤ finitePart h)
    (hpq : ∀ d, min (p d) (ofOrd h) = min (q d) (ofOrd h))
    (d : X) (hd : p d < ofOrd h) : normalize j p d = normalize j q d := by
  have he := eq_of_cap_eq_lt (hpq d) hd
  rcases ExtOrd.cases (p d) with hb | ht | ⟨a, ha⟩
  · simp [normalize, hb, ← he]
  · grind
  rw [normalize_ofOrd ha, normalize_ofOrd (he.symm.trans ha)]
  exact encode_congr_below hh (values_prefix hpq) (ofOrd_lt_ofOrd.mp (by grind))

end Profile

end
end VaughtConjecture.Knight.PairedSlotEncoding
