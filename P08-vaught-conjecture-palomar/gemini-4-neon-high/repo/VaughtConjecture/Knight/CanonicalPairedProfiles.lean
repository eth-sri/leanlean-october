/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PairedSlotProfiles
public import VaughtConjecture.Knight.PairedSlotComparison

@[expose] public section

namespace VaughtConjecture.Knight
open Transform Value ExtOrd PairedSlotEncoding PairedSlotProfiles SharpWitnessComposition
noncomputable section

namespace CanonicalPairedProfiles

private def codeOrd (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : Ordinal.{0} :=
  Ordinal.omega0 * block j S a + offset j S a

private def codedValues (j : ℕ) (S : Finset Ordinal.{0}) : Finset Ordinal.{0} :=
  S.image (codeOrd j S)

private theorem orbit_codeOrd_iff {j : ℕ} {S : Finset Ordinal.{0}} {a : Ordinal.{0}} (ha : a ∈ S) :
    Orbit j (codedValues j S) (codeOrd j S a) ↔ Orbit j S a := by
  classical
  refine ⟨fun ⟨_, b, hb, hbj, hba⟩ => ?_, fun hoa => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb
    rw [codeOrd, finitePart_mul_add] at hbj
    have hob : Orbit j S b := by by_contra hn; simp only [offset, ite_eq_right hn, lt_self_iff_false] at hbj
    have he : block j S b = block j S a := by
      simp only [codeOrd, limitPart_mul_add] at hba
      have hz (n : ℕ) : blockIdx (Ordinal.omega0 * n) = (n : Ordinal.{0}) := by simpa only [Nat.cast_zero, add_zero] using blockIdx_mul_add n 0
      simpa only [hz, Nat.cast_inj] using congrArg blockIdx hba
    by_contra hoa; simp only [block, ite_eq_left hob, ite_eq_right hoa] at he; omega
  · obtain ⟨b, hb, hbj, hk⟩ := orbit_witness_key hoa
    exact ⟨by rw [codeOrd, finitePart_mul_add]; exact offset_le _ _ _, codeOrd j S b, Finset.mem_image_of_mem _ hb,
      by simpa only [codeOrd, finitePart_mul_add, offset, ite_eq_left (orbit_of_invisible hb hbj)] using hbj,
      by simp only [codeOrd, limitPart_mul_add, block_eq_of_key_eq hb ha hk]⟩

private theorem key_codeOrd_eq {j : ℕ} {S : Finset Ordinal.{0}} {a b : Ordinal.{0}}
    (ha : a ∈ S) (hb : b ∈ S) (hk : key j S a = key j S b) :
    key j (codedValues j S) (codeOrd j S a) = key j (codedValues j S) (codeOrd j S b) := by
  classical
  by_cases hoa : Orbit j S a
  · rw [key, key, ite_eq_left ((orbit_codeOrd_iff ha).mpr hoa),
      ite_eq_left ((orbit_codeOrd_iff hb).mpr ((orbit_iff_of_key_eq ha hb hk).mp hoa)),
      codeOrd, codeOrd, limitPart_mul_add, limitPart_mul_add, block_eq_of_key_eq ha hb hk]
  · have hob : ¬ Orbit j S b := fun h => hoa ((orbit_iff_of_key_eq ha hb hk).mpr h)
    have : a = b := by simpa only [key, ite_eq_right hoa, ite_eq_right hob] using hk
    rw [this]

private theorem key_codeOrd_lt {j : ℕ} {S : Finset Ordinal.{0}} {a b : Ordinal.{0}}
    (ha : a ∈ S) (hk : key j S a < key j S b) :
    key j (codedValues j S) (codeOrd j S a) < key j (codedValues j S) (codeOrd j S b) := by
  have hlt : codeOrd j S a < limitPart (codeOrd j S b) := by
    rw [codeOrd, codeOrd, limitPart_mul_add]; exact code_add_lt_mul (Nat.cast_lt.mpr (block_lt_of_key_lt ha hk)) _
  exact (key_le _ _ _).trans_lt (hlt.trans_le (by unfold key; split_ifs; exacts [le_rfl, limitPart_le _]))

private theorem rank_codeOrd {j : ℕ} {S : Finset Ordinal.{0}} {a : Ordinal.{0}} (ha : a ∈ S) :
    PairedSlotEncoding.rank j (codedValues j S) (codeOrd j S a) = PairedSlotEncoding.rank j S a := by
  classical
  let rep (x : Ordinal.{0}) (hx : x ∈ PairedSlotEncoding.keys j S) := Classical.choose (Finset.mem_image.mp hx)
  have hrep (x) (hx : x ∈ PairedSlotEncoding.keys j S) : rep x hx ∈ S ∧ key j S (rep x hx) = x := Classical.choose_spec (Finset.mem_image.mp hx)
  symm; unfold PairedSlotEncoding.rank
  refine Finset.card_bij (fun x hx => key j (codedValues j S) (codeOrd j S (rep x (Finset.mem_filter.mp hx).1)))
    (fun x hx => ?_) (fun x hx y hy he => ?_) (fun y hy => ?_)
  · obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hx; obtain ⟨hr, he⟩ := hrep x hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hr), key_codeOrd_lt hr (he.symm ▸ hl)⟩
  · obtain ⟨hr, hx'⟩ := hrep x (Finset.mem_filter.mp hx).1; obtain ⟨hs, hy'⟩ := hrep y (Finset.mem_filter.mp hy).1
    rcases lt_trichotomy (key j S (rep x (Finset.mem_filter.mp hx).1)) (key j S (rep y (Finset.mem_filter.mp hy).1)) with h | h | h
    · exact ((key_codeOrd_lt hr h).ne he).elim
    · exact hx'.symm.trans (h.trans hy')
    · exact ((key_codeOrd_lt hs h).ne he.symm).elim
  · obtain ⟨hy, hlt⟩ := Finset.mem_filter.mp hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    have hk : key j S b ∈ PairedSlotEncoding.keys j S := Finset.mem_image_of_mem _ hb
    have hba : key j S b < key j S a := by
      rcases lt_trichotomy (key j S b) (key j S a) with h | h | h
      · exact h
      · exact (hlt.ne (key_codeOrd_eq hb ha h)).elim
      · exact (lt_asymm hlt (key_codeOrd_lt ha h)).elim
    exact ⟨key j S b, Finset.mem_filter.mpr ⟨hk, hba⟩, key_codeOrd_eq (hrep _ hk).1 hb (hrep _ hk).2⟩

private theorem encode_codeOrd {j : ℕ} {S : Finset Ordinal.{0}} {a : Ordinal.{0}} (ha : a ∈ S) :
    encode j (codedValues j S) (codeOrd j S a) = encode j S a := by
  classical
  have hr := rank_codeOrd (j := j) ha
  by_cases ho : Orbit j S a
  · simp only [encode, block, offset, ite_eq_left ho, ite_eq_left ((orbit_codeOrd_iff ha).mpr ho), hr]
    rw [codeOrd, finitePart_mul_add, offset, ite_eq_left ho]
  · simp only [encode, block, offset, ite_eq_right ho, ite_eq_right (fun h => ho ((orbit_codeOrd_iff ha).mp h)), hr]

private theorem normalize_idempotent {X : Type*} [Fintype X] (j : ℕ) (p : X → ExtOrd) :
    PairedSlotEncoding.normalize j (PairedSlotEncoding.normalize j p) = PairedSlotEncoding.normalize j p := by
  classical
  have hval : values (PairedSlotEncoding.normalize j p) = codedValues j (values p) := by
    ext a; rw [mem_values, codedValues, Finset.mem_image]
    refine ⟨fun ⟨d, hd⟩ => ?_, fun ⟨b, hb, hba⟩ => let ⟨d, hd⟩ := mem_values.mp hb; ⟨d, hba ▸ normalize_ofOrd hd⟩⟩
    rcases ExtOrd.cases (p d) with hb | ht | ⟨b, hb⟩
    · simp only [PairedSlotEncoding.normalize, hb] at hd; exact (ofOrd_ne_bot _ hd.symm).elim
    · simp only [PairedSlotEncoding.normalize, ht] at hd; exact (ofOrd_ne_top _ hd.symm).elim
    · exact ⟨b, mem_values.mpr ⟨d, hb⟩, ofOrd_inj.mp ((normalize_ofOrd hb).symm.trans hd)⟩
  funext d
  rcases ExtOrd.cases (p d) with hb | ht | ⟨a, ha⟩
  · simp only [PairedSlotEncoding.normalize, hb]
  · simp only [PairedSlotEncoding.normalize, ht]
  · rw [normalize_ofOrd (normalize_ofOrd ha), hval, normalize_ofOrd ha]
    exact encode_codeOrd (mem_values.mpr ⟨d, ha⟩)

private def lowerGroups (j : ℕ) (S : Finset Ordinal.{0}) (h : Ordinal.{0}) : ℕ :=
  ((PairedSlotEncoding.keys j S).filter (· < h)).card

private theorem cut_le_next_slot {j B : ℕ} {S : Finset Ordinal.{0}}
    (hc : ∀ a ∈ S, encode j S a = ofOrd a) (hu : ∃ a ∈ S, Ordinal.omega0 * B + j ≤ a) :
    (Ordinal.omega0 : Ordinal.{0}) * B + j ≤ Ordinal.omega0 * (2 * lowerGroups j S (Ordinal.omega0 * B + j) + 1 : ℕ) + j := by
  classical
  let h := Ordinal.omega0 * B + j
  obtain ⟨a, haU, hmin⟩ := (S.filter (h ≤ ·)).exists_min_image id
    (let ⟨a, ha, hh⟩ := hu; ⟨a, Finset.mem_filter.mpr ⟨ha, hh⟩⟩)
  obtain ⟨ha, hha⟩ := Finset.mem_filter.mp haU
  have he : a = codeOrd j S a := (ofOrd_inj.mp (hc a ha)).symm
  by_cases hk : key j S a < h
  · have hr : PairedSlotEncoding.rank j S a < lowerGroups j S h := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hk⟩).mpr
        ⟨key j S a, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ha, hk⟩, by simp⟩)
    have hb : block j S a ≤ 2 * lowerGroups j S h + 1 := by unfold block; split_ifs <;> omega
    exact hha.trans (he ▸ add_le_add (by gcongr) (Nat.cast_le.mpr (offset_le j S a)))
  · have hr : PairedSlotEncoding.rank j S a = lowerGroups j S h := congrArg Finset.card (by
      ext x; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hx, hxa⟩ => ?_, fun ⟨hx, hxh⟩ => ⟨hx, hxh.trans_le (not_lt.mp hk)⟩⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      have hba : b < a := not_le.mp fun h => hxa.not_ge (key_mono j S h)
      have hbh : b < h := not_le.mp fun h => hba.not_ge (hmin b (Finset.mem_filter.mpr ⟨hb, h⟩))
      exact ⟨Finset.mem_image_of_mem _ hb, (key_le j S b).trans_lt hbh⟩)
    by_cases ho : Orbit j S a
    · obtain ⟨b, hb, hbj, hba⟩ := ho.2
      have hhb : h ≤ b := (not_lt.mp hk).trans (by simpa only [key, ite_eq_left ho, ← hba] using limitPart_le b)
      have haj : finitePart a < j := (finitePart_le_of_le_of_limitPart_eq (hmin b (Finset.mem_filter.mpr ⟨hb, hhb⟩)) hba.symm).trans_lt hbj
      have hB : B ≤ 2 * lowerGroups j S h + 1 := by
        by_contra hn
        have hblock : block j S a ≤ B := by simp only [block, ite_eq_left ho, hr]; omega
        have hsmall : a < h := he ▸ ((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr
          (show offset j S a < j by simpa only [offset, ite_eq_left ho] using haj))).trans_le (add_le_add (by gcongr) le_rfl)
        exact hsmall.not_ge hha
      exact add_le_add (by gcongr) le_rfl
    · exact hha.trans_eq (he.trans (by simp only [codeOrd, block, offset, ite_eq_right ho, hr]; rfl))

private theorem normalize_upper {X : Type*} [Fintype X] {j B : ℕ} {p q : X → ExtOrd}
    (hc : PairedSlotEncoding.normalize j p = p) (hp : ∀ d, p d ≠ ⊤)
    (hag : ∀ d, min (p d) (ofOrd (Ordinal.omega0 * B + j)) = min (q d) (ofOrd (Ordinal.omega0 * B + j)))
    (d : X) (hd : ofOrd (Ordinal.omega0 * B + j) ≤ q d) :
    ofOrd (Ordinal.omega0 * B + j) ≤ PairedSlotEncoding.normalize j q d := by
  classical
  let h := Ordinal.omega0 * B + j
  have hv : j ≤ finitePart h := by simp only [h, finitePart_mul_add, le_refl]
  have hpd : ofOrd h ≤ p d := min_eq_right_iff.mp ((hag d).trans (min_eq_right hd))
  have hu : ∃ a ∈ values p, h ≤ a := by
    rcases ExtOrd.cases (p d) with hb | ht | ⟨a, ha⟩
    · exact (ofOrd_ne_bot h (le_bot_iff.mp (hb ▸ hpd))).elim
    · exact (hp d ht).elim
    · exact ⟨a, mem_values.mpr ⟨d, ha⟩, ofOrd_le_ofOrd.mp (ha ▸ hpd)⟩
  have hbound := cut_le_next_slot (B := B)
    (fun a ha => let ⟨e, he⟩ := mem_values.mp ha; (normalize_ofOrd he).symm.trans ((congrFun hc e).trans he)) hu
  have hl : lowerGroups j (values p) h = lowerGroups j (values q) h := congrArg Finset.card (keys_prefix hv (values_prefix hag))
  rw [hl] at hbound
  rcases ExtOrd.cases (q d) with hb | ht | ⟨a, ha⟩
  · exact (ofOrd_ne_bot h (le_bot_iff.mp (hb ▸ hd))).elim
  · simp only [PairedSlotEncoding.normalize, ht, le_top]
  · have haS : a ∈ values q := mem_values.mpr ⟨d, ha⟩
    have hha : h ≤ a := ofOrd_le_ofOrd.mp (ha ▸ hd)
    by_cases hk : key j (values q) a < h
    · have ho : Orbit j (values q) a := by by_contra hn; simp only [key, ite_eq_right hn] at hk; exact hk.not_ge hha
      obtain ⟨b, hbS, hbj, hba⟩ := ho.2
      have hbh : b < h := invisible_lt_cut hbj hv (by simpa only [key, ite_eq_left ho, ← hba] using hk)
      obtain ⟨e, he⟩ := mem_values.mp hbS
      have hlow : PairedSlotEncoding.normalize j q e = q e := by
        have heqOld : p e = q e := (eq_of_cap_eq_lt (hag e).symm (he ▸ ofOrd_lt_ofOrd.mpr hbh)).symm
        exact (normalize_prefix hv hag e (heqOld ▸ he ▸ ofOrd_lt_ofOrd.mpr hbh)).symm.trans ((congrFun hc e).trans heqOld)
      have haround : ofOrd a ≤ extVisibilityReplace (ofOrd b) j j := by
        rw [extVisibilityReplace_ofOrd, visibilityReplace, ite_eq_left hbj, ordinalReplace, hba]
        exact ofOrd_le_ofOrd.mpr ((limitPart_add_finitePart a).symm.trans_le (add_le_add_right (Nat.cast_le.mpr ho.1) _))
      have hround : extVisibilityReplace (ofOrd b) j j = ofOrd h :=
        le_antisymm ((evr_mono (ofOrd_lt_ofOrd.mpr hbh).le le_rfl).trans_eq (selfVis_ofOrd_iff.mpr hv)) ((ofOrd_le_ofOrd.mpr hha).trans haround)
      have heq : ofOrd a = ofOrd h := le_antisymm (haround.trans_eq hround) (ofOrd_le_ofOrd.mpr hha)
      have hw := (PairedSlotIncoming.encoder_bounded j (values q)).comm (ofOrd b) j j le_rfl le_rfl
      rw [hround, ← heq, PairedSlotIncoming.encoder_at haS, ← he, PairedSlotIncoming.encoder_profile, hlow, he, hround] at hw
      rw [normalize_ofOrd ha, hw]
    · have hr : lowerGroups j (values q) h ≤ PairedSlotEncoding.rank j (values q) a :=
        Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans_le (not_lt.mp hk)⟩
      rw [normalize_ofOrd ha]
      refine ofOrd_le_ofOrd.mpr (hbound.trans ?_)
      by_cases ho : Orbit j (values q) a
      · have hb : 2 * lowerGroups j (values q) h + 1 < block j (values q) a := by simp only [block, ite_eq_left ho]; omega
        exact (code_add_lt_mul (Nat.cast_lt.mpr hb) j).le.trans le_self_add
      · have hb : 2 * lowerGroups j (values q) h + 1 ≤ block j (values q) a := by simp only [block, ite_eq_right ho]; omega
        exact add_le_add (by gcongr) (by simp only [offset, ite_eq_right ho, le_refl])

variable (X : Type*) [Fintype X] (j : ℕ)

def inventory : Set (X → ExtOrd) := {p | PairedSlotEncoding.normalize j p = p ∧ ∀ d, p d ≠ ⊤}

theorem inventory_coded {p : X → ExtOrd} (hp : p ∈ inventory X j) (d : X) :
    p d ∈ codedAlphabet (2 * Fintype.card X) j := by
  rw [← congrFun hp.1 d]; exact normalize_mem j p d (hp.2 d)

theorem inventory_finite : (inventory X j).Finite :=
  (codedLabellings_finite X (2 * Fintype.card X) j).subset fun _ hp => inventory_coded X j hp

theorem inventory_short {p : X → ExtOrd} (hp : p ∈ inventory X j) (d : X) : Short j (p d) := by
  rw [← congrFun hp.1 d]; exact normalize_short j p d

theorem inventory_bound {p : X → ExtOrd} (hp : p ∈ inventory X j) (d : X) : p d ≤ sourceCeiling j X := by
  rw [← congrFun hp.1 d]; exact normalize_le_ceiling hp.2 d

theorem normalize_mem_inventory {p : X → ExtOrd} (hp : ∀ d, p d ≠ ⊤) : PairedSlotEncoding.normalize j p ∈ inventory X j :=
  ⟨normalize_idempotent j p, fun d => by
    rcases ExtOrd.cases (p d) with hb | ht | ⟨a, ha⟩
    · simpa only [PairedSlotEncoding.normalize, hb] using (hb ▸ hp d : (⊥ : ExtOrd) ≠ ⊤)
    · exact (hp d ht).elim
    · rw [normalize_ofOrd ha]; exact ofOrd_ne_top _⟩

theorem normalize_cap {a p : X → ExtOrd} {B : ℕ} (ha : a ∈ inventory X j)
    (hag : ∀ d, min (a d) (ofOrd (Ordinal.omega0 * B + j)) = min (p d) (ofOrd (Ordinal.omega0 * B + j))) (d : X) :
    min (PairedSlotEncoding.normalize j p d) (ofOrd (Ordinal.omega0 * B + j)) = min (a d) (ofOrd (Ordinal.omega0 * B + j)) := by
  by_cases hd : a d < ofOrd (Ordinal.omega0 * B + j)
  · rw [← normalize_prefix (by simp only [finitePart_mul_add, le_refl]) hag d hd, ha.1]
  · have hpd : ofOrd (Ordinal.omega0 * B + j) ≤ p d :=
      min_eq_right_iff.mp ((hag d).symm.trans (min_eq_right (not_lt.mp hd)))
    rw [min_eq_right (normalize_upper ha.1 ha.2 hag d hpd), min_eq_right (not_lt.mp hd)]

end CanonicalPairedProfiles

namespace CanonicalPairedInverse

def grid (j b : ℕ) : ExtOrd := ofOrd (Ordinal.omega0 * b + j)

theorem grid_visible (j b : ℕ) : SelfVis j (grid j b) :=
  selfVis_ofOrd_iff.mpr (by simp only [finitePart_mul_add, le_refl])

private def freeBlocks (j : ℕ) (S : Finset Ordinal.{0}) (B : ℕ) : Finset ℕ := by
  classical exact (Finset.range (B + 1)).filter fun b => ¬ ∃ a ∈ S, Orbit j S a ∧ block j S a = b

private def patch (j : ℕ) (S : Finset Ordinal.{0}) (B : ℕ) (x : ExtOrd) : ExtOrd :=
  (freeBlocks j S B).sup fun b => stepShifter b ⊥ (grid j b) x

private def inverse (j : ℕ) (S : Finset Ordinal.{0}) (B : ℕ) (x : ExtOrd) : ExtOrd :=
  max (PairedSlotDecoder.occupied j S x) (patch j S B x)

private theorem inverse_witness (j : ℕ) (S : Finset Ordinal.{0}) (B : ℕ) : Witness (gTop j) (inverse j S B) :=
  (PairedSlotDecoder.occupied_witness j S).max
    (Witness.finset_sup (MixedGradeInterpolation.zero_witness j) _ fun b _ =>
      Witness.stepLimit j b bot_le (selfVis_bot j) (grid_visible j b))

private theorem inverse_encode {j B : ℕ} {S : Finset Ordinal.{0}}
    (hc : ∀ a ∈ S, min (encode j S a) (grid j B) = min (ofOrd a) (grid j B)) {a : Ordinal.{0}} (ha : a ∈ S) :
    inverse j S B (encode j S a) = ofOrd a := by
  classical
  rw [inverse, PairedSlotDecoder.occupied_encode ha, max_eq_left]
  refine Finset.sup_le fun b hb => ?_
  obtain ⟨hbB, hbfree⟩ := Finset.mem_filter.mp hb
  have hbB : b ≤ B := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hbB
  by_cases hba : b ≤ block j S a
  · refine (PairedSlotDecoder.step_zero_le _ _ _).trans ((le_min ?_ (ofOrd_le_ofOrd.mpr (add_le_add (by gcongr) le_rfl))).trans ((hc a ha) ▸ min_le_left (ofOrd a) (grid j B)))
    rcases lt_or_eq_of_le hba with hlt | heq
    · exact ofOrd_le_ofOrd.mpr ((code_add_lt_mul (Nat.cast_lt.mpr hlt) j).le.trans le_self_add)
    · simp only [encode, offset, ite_eq_right (fun ho => hbfree ⟨a, ha, ho, heq.symm⟩), grid, heq, le_refl]
  · rw [encode, stepShifter_of_lt (ofOrd_ne_bot _) (ofOrd_lt_ofOrd.mpr (code_add_lt_mul (Nat.cast_lt.mpr (not_le.mp hba)) _))]
    exact bot_le

private theorem grid_reaches {j B : ℕ} {S : Finset Ordinal.{0}}
    (hc : ∀ a ∈ S, min (encode j S a) (grid j B) = min (ofOrd a) (grid j B)) {b : ℕ} (hb : b ≤ B) :
    grid j b ≤ inverse j S B (grid j b) := by
  classical
  by_cases hh : ∃ a ∈ S, Orbit j S a ∧ block j S a = b
  · obtain ⟨a, ha, ho, hab⟩ := hh; obtain ⟨v, hv, hvj, hva⟩ := ho.2
    have hov := orbit_of_invisible hv hvj
    have hvb : block j S v = b := (block_eq_of_key_eq hv ha (by simp only [key, ite_eq_left hov, ite_eq_left ho, hva])).trans hab
    have he : encode j S v < grid j B := by
      simp only [encode, offset, ite_eq_left hov, hvb, grid]
      exact ofOrd_lt_ofOrd.mpr (((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hvj)).trans_le (add_le_add (by gcongr) le_rfl))
    have hsrc : extVisibilityReplace (encode j S v) j j = grid j b := by
      simp only [encode, offset, ite_eq_left hov, hvb, extVisibilityReplace_ofOrd, visibilityReplace,
        finitePart_mul_add, ite_eq_left hvj, ordinalReplace, limitPart_mul_add, grid]
    have hcomm := (inverse_witness j S B).clause5 (encode j S v) j (by rw [gTop_of_le le_rfl]; exact le_top) j le_rfl
    rw [hsrc, inverse_encode hc hv, ← eq_of_cap_eq_lt (hc v hv) he, hsrc] at hcomm
    exact hcomm.ge
  · exact (stepShifter_of_ge (ofOrd_le_ofOrd.mpr le_self_add)).symm.trans_le
      ((Finset.le_sup (f := fun n => stepShifter n ⊥ (grid j n) (grid j b))
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hh⟩)).trans (le_max_right _ _))

private theorem inverse_grid {j B : ℕ} {S : Finset Ordinal.{0}}
    (hc : ∀ a ∈ S, min (encode j S a) (grid j B) = min (ofOrd a) (grid j B)) {b : ℕ} (hb : b < B) :
    inverse j S B (grid j b) = grid j b := by
  classical
  refine le_antisymm (max_le (Finset.sup_le fun a ha => ?_) (Finset.sup_le fun n _ => ?_)) (grid_reaches hc hb.le)
  · by_cases hab : block j S a ≤ b
    · have hes : encode j S a ≤ grid j b := ofOrd_le_ofOrd.mpr (add_le_add (by gcongr) (Nat.cast_le.mpr (offset_le j S a)))
      have hea := eq_of_cap_eq_lt (hc a ha) (hes.trans_lt (ofOrd_lt_ofOrd.mpr ((code_add_lt_mul (Nat.cast_lt.mpr hb) j).trans_le le_self_add)))
      refine (PairedSlotDecoder.piece_le j S a _).trans ?_
      rw [PairedSlotDecoder.ceiling_eq_replace ha, ← hea]
      exact (evr_mono hes le_rfl).trans_eq (grid_visible j b)
    · have hlt : grid j b < ofOrd (Ordinal.omega0 * block j S a) := ofOrd_lt_ofOrd.mpr (code_add_lt_mul (Nat.cast_lt.mpr (not_le.mp hab)) j)
      unfold PairedSlotDecoder.piece; split_ifs
      · rw [grid, FiniteOrbitEmbedding.ray_ofOrd, limitPart_mul_add,
          ite_eq_left (by simpa only [Nat.cast_zero, add_zero] using code_add_lt_mul (Nat.cast_lt.mpr (not_le.mp hab)) 0)]
        exact bot_le
      · change stepShifter (block j S a) ⊥ (ofOrd a) (ofOrd (Ordinal.omega0 * b + j)) ≤ grid j b
        rw [stepShifter_of_lt (ofOrd_ne_bot _) hlt]; exact bot_le
  · by_cases hn : n ≤ b
    · exact (PairedSlotDecoder.step_zero_le _ _ _).trans (ofOrd_le_ofOrd.mpr (add_le_add (by gcongr) le_rfl))
    · change stepShifter n ⊥ (grid j n) (ofOrd (Ordinal.omega0 * b + j)) ≤ grid j b
      rw [stepShifter_of_lt (ofOrd_ne_bot _) (ofOrd_lt_ofOrd.mpr (code_add_lt_mul (Nat.cast_lt.mpr (not_le.mp hn)) j))]
      exact bot_le

theorem exists_supported_inverse {X : Type*} [Fintype X] {j B : ℕ} {a p : X → ExtOrd}
    (ha : a ∈ CanonicalPairedProfiles.inventory X j) (hp : ∀ d, p d ≠ ⊤)
    (hag : ∀ d, min (a d) (grid j B) = min (p d) (grid j B)) :
    ∃ κ : ExtOrd → ExtOrd, Witness (gTop j) κ ∧
      (∀ d, κ (PairedSlotEncoding.normalize j p d) = p d) ∧ (∀ b < B, κ (grid j b) = grid j b) ∧ grid j B ≤ κ (grid j B) ∧
      (∀ d, a d < grid j B → ∀ k ≤ j, ∀ i ≤ k, κ (extVisibilityReplace (a d) k i) = extVisibilityReplace (a d) k i) := by
  have hcap : ∀ v ∈ values p, min (encode j (values p) v) (grid j B) = min (ofOrd v) (grid j B) := fun v hv => by
    obtain ⟨d, hd⟩ := mem_values.mp hv
    have he := CanonicalPairedProfiles.normalize_cap X j ha hag d
    rw [normalize_ofOrd hd] at he; exact he.trans (by simpa only [hd, grid] using hag d)
  have hnorm : ∀ d, inverse j (values p) B (PairedSlotEncoding.normalize j p d) = p d := fun d => by
    rcases ExtOrd.cases (p d) with hb | ht | ⟨v, hv⟩
    · simp only [PairedSlotEncoding.normalize, hb, (inverse_witness j (values p) B).bot]
    · exact (hp d ht).elim
    · rw [normalize_ofOrd hv, inverse_encode hcap (mem_values.mpr ⟨d, hv⟩), hv]
  refine ⟨inverse j (values p) B, inverse_witness j (values p) B, hnorm,
    fun b hb => inverse_grid hcap hb, grid_reaches hcap le_rfl, fun d hd k hk i hi => ?_⟩
  have hn : PairedSlotEncoding.normalize j p d = a d := by rw [← normalize_prefix (by simp only [finitePart_mul_add, le_refl]) hag d hd, ha.1]
  have hr : inverse j (values p) B (a d) = a d := (congrArg _ hn.symm).trans ((hnorm d).trans (eq_of_cap_eq_lt (hag d) hd).symm)
  rw [(inverse_witness j (values p) B).clause5 _ k (by rw [gTop_of_le hk]; exact le_top) i hi, hr]

end CanonicalPairedInverse
end
end VaughtConjecture.Knight
