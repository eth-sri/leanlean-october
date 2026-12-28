/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CanonicalPairedProfiles

/-! # Supported inverse with fixed unused grid endpoints

Occupied rays read the original observations. At every unhosted block through
the retained cut, an added constant step fixes that block's grid endpoint.
Hosted blocks retain their affine rays instead: a constant patch there would
destroy the invisible observations. This is separate from right-filled decoding.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.CanonicalPairedInverse
open Transform Value ExtOrd PairedSlotEncoding
noncomputable section

def grid (j b : ℕ) : ExtOrd := ofOrd (Ordinal.omega0 * b + j)

def freeBlocks (j : ℕ) (S : Finset Ordinal.{0}) (B : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (B + 1)).filter
    fun b => ¬ ∃ a ∈ S, Orbit j S a ∧ block j S a = b

def patch (j : ℕ) (S : Finset Ordinal.{0}) (B : ℕ) (x : ExtOrd) : ExtOrd :=
  (freeBlocks j S B).sup fun b => stepShifter b ⊥ (grid j b) x

def inverse (j : ℕ) (S : Finset Ordinal.{0}) (B : ℕ) (x : ExtOrd) : ExtOrd :=
  max (PairedSlotDecoder.occupied j S x) (patch j S B x)

theorem grid_visible (j b) : SelfVis j (grid j b) := by
  apply selfVis_ofOrd_iff.mpr
  simp [finitePart_mul_add]

theorem inverse_witness (j S B) :
    Witness (gTop j) (inverse j S B) :=
  (PairedSlotDecoder.occupied_witness j S).max
    (Witness.finset_sup (MixedGradeInterpolation.zero_witness j) _
      (by grind [Witness.stepLimit, bot_le, selfVis_bot, grid_visible]))

section Relative
variable {j B : ℕ} {S : Finset Ordinal.{0}}
  (hc : ∀ a ∈ S, min (encode j S a) (grid j B) = min (ofOrd a) (grid j B))
include hc

theorem encoded_low {a} (ha : a ∈ S) (hl : encode j S a < grid j B) :
    encode j S a = ofOrd a := by grind

theorem original_reaches {a} (ha : a ∈ S) {b}
    (hb : b ≤ B) (he : grid j b ≤ encode j S a) : grid j b ≤ ofOrd a := by
  have hcut : grid j b ≤ grid j B := ofOrd_le_ofOrd.mpr (by simp_all [add_le_add])
  grind

theorem patch_encode_le {a} (ha : a ∈ S) :
    patch j S B (encode j S a) ≤ ofOrd a := by
  classical
  apply Finset.sup_le
  intro b hb
  obtain := Finset.mem_filter.mp hb
  by_cases hba : b ≤ block j S a
  · apply (PairedSlotDecoder.step_zero_le ..).trans
    apply original_reaches hc ha (by grind)
    rcases lt_or_eq_of_le hba with hlt | heq
    · exact ofOrd_le_ofOrd.mpr ((code_add_lt_mul (Nat.cast_lt.mpr hlt) j).le.trans
        le_self_add)
    grind [encode, offset, grid]
  simp_all [encode, stepShifter_of_lt, code_add_lt_mul]

theorem inverse_encode {a} (ha : a ∈ S) :
    inverse j S B (encode j S a) = ofOrd a := by
  grind [inverse, PairedSlotDecoder.occupied_encode, patch_encode_le]

theorem occupied_grid_le {b} (hb : b < B) :
    PairedSlotDecoder.occupied j S (grid j b) ≤ grid j b := by
  classical
  apply Finset.sup_le
  intro a ha
  by_cases block j S a ≤ b
  · have hes : encode j S a ≤ grid j b := ofOrd_le_ofOrd.mpr
      (by simp_all [add_le_add, offset_le])
    have hgrid : grid j b < grid j B := ofOrd_lt_ofOrd.mpr
      ((code_add_lt_mul (Nat.cast_lt.mpr hb) j).trans_le le_self_add)
    apply (PairedSlotDecoder.piece_le j S a _).trans
    grind [PairedSlotDecoder.ceiling_eq_replace, evr_mono, grid_visible]
  have hlt : grid j b < ofOrd (Ordinal.omega0 * block j S a) :=
    ofOrd_lt_ofOrd.mpr (by simp_all [code_add_lt_mul])
  unfold PairedSlotDecoder.piece
  split_ifs
  · simp_all [grid, FiniteOrbitEmbedding.ray_ofOrd, limitPart_mul_add]
  grind [stepShifter]

omit hc in
theorem patch_grid_le (b) : patch j S B (grid j b) ≤ grid j b := by
  classical
  apply Finset.sup_le
  intro n _
  by_cases n ≤ b
  · apply (PairedSlotDecoder.step_zero_le ..).trans
    exact ofOrd_le_ofOrd.mpr (by simp_all [add_le_add])
  change stepShifter n ⊥ _ (ofOrd _) ≤ grid j b
  simp_all [stepShifter_of_lt, code_add_lt_mul]

/-- Every retained grid point is reached. A hosted block is supplied by its
actual invisible anchor, not by a constant patch over that anchor. -/
theorem grid_reaches {b} (hb : b ≤ B) : grid j b ≤ inverse j S B (grid j b) := by
  classical
  by_cases hh : ∃ a ∈ S, Orbit j S a ∧ block j S a = b
  · obtain ⟨a, ha, ho, hab⟩ := hh
    obtain ⟨v, hv, hvj, hva⟩ := ho.2
    have hov := orbit_of_invisible hv hvj
    have hkv : key j S v = key j S a := by
      grind [key]
    have hvb : block j S v = b := by grind [block_eq_of_key_eq]
    have hfix := encoded_low hc hv (by
      simp only [encode, offset, ite_eq_left hov, hvb, grid]
      exact ofOrd_lt_ofOrd.mpr (lt_of_lt_of_le
        ((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hvj))
        (by simp_all [add_le_add])))
    have hread := inverse_encode hc hv
    have hw := inverse_witness j S B
    have hsrc : extVisibilityReplace (encode j S v) j j = grid j b := by
      grind [encode, offset, extVisibilityReplace_ofOrd, visibilityReplace, finitePart_mul_add, ordinalReplace, limitPart_mul_add, grid]
    have hcomm := hw.clause5 (encode j S v) j (by simp [gTop_of_le])
      j le_rfl
    grind
  · have hm : b ∈ freeBlocks j S B :=
      Finset.mem_filter.mpr (by grind)
    have hs : stepShifter b ⊥ _ (grid j b) = grid j b :=
      stepShifter_of_ge (ofOrd_le_ofOrd.mpr le_self_add)
    grind [patch, Finset.le_sup, inverse]

theorem inverse_grid {b} (hb : b < B) : inverse j S B (grid j b) = grid j b :=
  le_antisymm (max_le (occupied_grid_le hc hb) (patch_grid_le b)) (grid_reaches hc hb.le)

end Relative

section Profile
variable {X : Type*} [Fintype X] {j B : ℕ} {a p : X → ExtOrd}

theorem encoded_cap
    (ha : a ∈ CanonicalPairedProfiles.inventory X j)
    (hag : ∀ d, min (a d) (grid j B) = min (p d) (grid j B)) :
    ∀ v ∈ values p, min (encode j (values p) v) (grid j B) =
      min (ofOrd v) (grid j B) := by
  intro v hv
  obtain ⟨d, hd⟩ := mem_values.mp hv
  have he := CanonicalPairedProfiles.normalize_cap X j ha hag d
  grind [normalize_ofOrd, grid]

theorem inverse_normalize
    (ha : a ∈ CanonicalPairedProfiles.inventory X j) (hp : ∀ d, p d ≠ ⊤)
    (hag : ∀ d, min (a d) (grid j B) = min (p d) (grid j B)) (d) :
    inverse j (values p) B (PairedSlotEncoding.normalize j p d) = p d := by
  rcases ExtOrd.cases (p d) with hb | ht | ⟨v, hv⟩
  · simp [PairedSlotEncoding.normalize, hb, (inverse_witness j _ B).bot]
  · grind
  rw [normalize_ofOrd hv, inverse_encode (encoded_cap ha hag) (mem_values.mpr (by grind)), hv]

/-- Only represented low anchors and their replacement orbits are fixed.
There is deliberately no identity assertion for unhosted invisible sources. -/
theorem inverse_supported
    (ha : a ∈ CanonicalPairedProfiles.inventory X j) (hp : ∀ d, p d ≠ ⊤)
    (hag : ∀ d, min (a d) (grid j B) = min (p d) (grid j B))
    (d) (hd : a d < grid j B) {k i} (hk : k ≤ j) (hi : i ≤ k) :
    inverse j (values p) B (extVisibilityReplace (a d) k i) =
      extVisibilityReplace (a d) k i := by
  have hn : PairedSlotEncoding.normalize j p d = a d := by
    rw [← normalize_prefix (by simp [finitePart_mul_add]) hag d hd, ha.1]
  have hr : inverse j (values p) B (a d) = a d := by
    grind [inverse_normalize]
  rw [(inverse_witness j _ B).clause5 _ k
    (by grind [gTop_of_le]) i hi, hr]

/-- A constructed supported inverse, with no supplied scalar map or alignment.
The canonical source and the proper repaired field vector agree at the same
original grid cut. The whole field inventory determines the normalizer. -/
theorem exists_supported_inverse
    (ha : a ∈ CanonicalPairedProfiles.inventory X j) (hp : ∀ d, p d ≠ ⊤)
    (hag : ∀ d, min (a d) (grid j B) = min (p d) (grid j B)) :
    ∃ κ : ExtOrd → ExtOrd,
      Witness (gTop j) κ ∧
      (∀ d, κ (PairedSlotEncoding.normalize j p d) = p d) ∧
      (∀ b < B, κ (grid j b) = grid j b) ∧
      grid j B ≤ κ (grid j B) ∧
      ∀ d, a d < grid j B → ∀ k ≤ j, ∀ i ≤ k,
        κ (extVisibilityReplace (a d) k i) = extVisibilityReplace (a d) k i := ⟨inverse j _ B, by simp [inverse_witness],
    inverse_normalize ha hp hag, by grind [inverse_grid, encoded_cap], grid_reaches (encoded_cap ha hag) le_rfl, by simp_all [inverse_supported]⟩

end Profile
end
end VaughtConjecture.Knight.CanonicalPairedInverse
