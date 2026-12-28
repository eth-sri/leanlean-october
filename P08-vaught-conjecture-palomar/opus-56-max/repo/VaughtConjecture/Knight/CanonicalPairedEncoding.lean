/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PairedSlotProfiles

/-! # Canonical paired normalization

The canonical inventory uses fixed points of paired normalization, not all short
coded profiles. These scalar facts retain the complete finite field inventory.
They do not change the refuted `PairedMixedGradeLayers` construction.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.CanonicalPairedEncoding
open Transform Value ExtOrd PairedSlotEncoding
noncomputable section

def codeOrd (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : Ordinal.{0} :=
  Ordinal.omega0 * block j S a + offset j S a

def codedValues (j : ℕ) (S : Finset Ordinal.{0}) : Finset Ordinal.{0} :=
  S.image (codeOrd j S)

theorem codeOrd_finitePart (j S a) :
    finitePart (codeOrd j S a) = offset j S a := finitePart_mul_add ..

theorem codeOrd_limitPart (j S a) :
    limitPart (codeOrd j S a) = Ordinal.omega0 * block j S a := limitPart_mul_add ..

theorem orbit_codeOrd_iff {j S a}
    (ha : a ∈ S) : Orbit j (codedValues j S) (codeOrd j S a) ↔ Orbit j S a := by
  classical
  constructor
  · rintro ⟨_, b, hb, hbj, hba⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb
    rw [codeOrd_finitePart] at hbj
    have hob : Orbit j S b := by
      grind [offset]
    have he : block j S b = block j S a := by
      simp_all [codeOrd_limitPart]
    grind [block]
  intro hoa
  obtain ⟨b, hb, hbj, hk⟩ := orbit_witness_key hoa
  have hob := orbit_of_invisible hb hbj
  refine ⟨by simp [codeOrd_finitePart, offset_le],
    codeOrd j S b, Finset.mem_image_of_mem _ hb, ?_, ?_⟩
  all_goals grind [codeOrd_finitePart, offset, codeOrd_limitPart, block_eq_of_key_eq]

theorem key_codeOrd_eq_of_key_eq {j S a b}
    (ha : a ∈ S) (hb : b ∈ S) (hk : key j S a = key j S b) :
    key j (codedValues j S) (codeOrd j S a) =
      key j (codedValues j S) (codeOrd j S b) := by
  grind [block_eq_of_key_eq, orbit_iff_of_key_eq, key, orbit_codeOrd_iff, codeOrd_limitPart]

theorem key_codeOrd_lt_of_key_lt {j S a b}
    (ha : a ∈ S) (hk : key j S a < key j S b) :
    key j (codedValues j S) (codeOrd j S a) <
      key j (codedValues j S) (codeOrd j S b) := by
  have hlt : codeOrd j S a < limitPart (codeOrd j S b) := by
    rw [codeOrd_limitPart]
    exact code_add_lt_mul (by simp_all [block_lt_of_key_lt]) _
  grind [key, limitPart_le]

theorem key_codeOrd_lt_iff {j S a b}
    (ha : a ∈ S) (hb : b ∈ S) :
    key j (codedValues j S) (codeOrd j S a) <
      key j (codedValues j S) (codeOrd j S b) ↔ key j S a < key j S b := by
  grind [lt_trichotomy, key_codeOrd_eq_of_key_eq, key_codeOrd_lt_of_key_lt]

theorem key_codeOrd_eq_iff {j S a b}
    (ha : a ∈ S) (hb : b ∈ S) :
    key j (codedValues j S) (codeOrd j S a) =
      key j (codedValues j S) (codeOrd j S b) ↔ key j S a = key j S b := by
  constructor
  · intro h
    rcases lt_trichotomy _ (key j S b) with hlt | he | hgt
    · exact ((key_codeOrd_lt_of_key_lt ha hlt).ne h).elim
    · assumption
    exact ((key_codeOrd_lt_of_key_lt hb hgt).ne h.symm).elim
  exact key_codeOrd_eq_of_key_eq ha hb

theorem rank_codeOrd {j} {S} {a}
    (ha : a ∈ S) : rank j (codedValues j S) (codeOrd j S a) = rank j S a := by
  classical
  let rep (x ) (hx : x ∈ PairedSlotEncoding.keys j S) :=
    Classical.choose (Finset.mem_image.mp hx)
  have rep_spec (x ) (hx ) :
      rep x hx ∈ S ∧ key j S (rep x hx) = x :=
    by grind
  symm
  apply Finset.card_bij (fun x hx =>
    key j _ (codeOrd j S (rep x (by grind))))
  · intro x hx
    obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hx
    obtain ⟨hr, he⟩ := rep_spec x hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ hr),
      by grind [key_codeOrd_lt_of_key_lt]⟩
  · grind [key_codeOrd_eq_iff]
  · intro y hy
    obtain ⟨hy, hlt⟩ := Finset.mem_filter.mp hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hw
    have hk : key j S b ∈ PairedSlotEncoding.keys j S := Finset.mem_image_of_mem _ hb
    have hm : key j S b ∈ (PairedSlotEncoding.keys j S).filter (fun x => x < key j S a) :=
      by grind [key_codeOrd_lt_iff]
    grind [key_codeOrd_eq_of_key_eq]

theorem encode_codeOrd {j S a}
    (ha : a ∈ S) : encode j (codedValues j S) (codeOrd j S a) = encode j S a := by
  grind [rank_codeOrd, orbit_codeOrd_iff, encode, block, offset, codeOrd_finitePart]

section Profile
variable {X : Type*} [Fintype X]

theorem values_normalize (j) (p : X → ExtOrd) :
    values (normalize j p) = codedValues j (values p) := by
  classical
  ext
  rw [mem_values, codedValues, Finset.mem_image]
  constructor
  · rintro ⟨d, hd⟩
    rcases ExtOrd.cases (p d) with hb | ht | ⟨b, hb⟩
    · simp [PairedSlotEncoding.normalize, hb] at hd
      grind [ofOrd_ne_bot]
    · simp [PairedSlotEncoding.normalize, ht] at hd
      grind [ofOrd_ne_top]
    exact ⟨b, mem_values.mpr (by grind), ofOrd_inj.mp ((normalize_ofOrd hb).symm.trans hd)⟩
  rintro ⟨b, hb, rfl⟩
  obtain ⟨d, hd⟩ := mem_values.mp hb
  exact ⟨d, normalize_ofOrd hd⟩

/-- Paired normalization is a retraction, with no bound on the original ordinals.
Literal top stays top; membership of the finite proper catalogue is separate. -/
theorem normalize_idempotent (j) (p : X → ExtOrd) :
    normalize j (normalize j p) = normalize j p := by
  funext d
  rcases ExtOrd.cases (p d) with hb | ht | ⟨a, ha⟩
  · simp_all [PairedSlotEncoding.normalize]
  · simp_all [PairedSlotEncoding.normalize]
  rw [normalize_ofOrd (normalize_ofOrd ha), values_normalize, normalize_ofOrd ha]
  exact encode_codeOrd (mem_values.mpr (by grind))

end Profile
end
end VaughtConjecture.Knight.CanonicalPairedEncoding
