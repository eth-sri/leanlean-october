module

public import VaughtConjecture.Knight.PairedSlotProfiles

@[expose] public section

namespace VaughtConjecture.Knight.PairedSlotComparison
open Transform Value ExtOrd PairedSlotEncoding PairedSlotDecoder
open scoped Classical
noncomputable section

private theorem low_group_transfer {j : ℕ} {S T : Finset Ordinal.{0}} {a h : Ordinal.{0}}
    (hh : j ≤ finitePart h) (heq : ∀ b, b < h → (b ∈ S ↔ b ∈ T)) (ha : a ∈ S) (hk : key j S a < h) :
    ∃ b ∈ T, b < h ∧ key j S a = key j T b ∧ block j S a = block j T b ∧ piece j S a = piece j T b := by
  obtain ⟨b, hb, hbh, hba⟩ := exists_low_key hh ha hk
  have ho_eq := orbit_iff_of_key_eq ha hb hba.symm
  have ho_tr := orbit_congr_below hh heq ((limitPart_le b).trans_lt hbh)
  have hbk : block j S a = block j T b := (block_eq_of_key_eq ha hb hba.symm).trans <| by
    simp only [block, rank_congr_below hh heq hbh, ho_tr]
  have hpc : piece j S a = piece j T b := by
    have h1 : piece j S a = piece j S b := by
      by_cases hoa : Orbit j S a
      · have hob := ho_eq.mp hoa
        have hl : limitPart a = limitPart b := by simpa only [key, ite_eq_left hoa, ite_eq_left hob] using hba.symm
        simp only [piece, ite_eq_left hoa, ite_eq_left hob, block_eq_of_key_eq ha hb hba.symm, hl]
      · have hob : ¬ Orbit j S b := fun h => hoa (ho_eq.mpr h)
        rw [show a = b by simpa only [key, ite_eq_right hoa, ite_eq_right hob] using hba.symm]
    exact h1.trans (by simp only [piece, block, rank_congr_below hh heq hbh, ho_tr])
  exact ⟨b, (heq b hbh).mp hb, hbh, hba.symm.trans (key_congr_below hh heq hbh), hbk, hpc⟩

private theorem gapStart_congr {j : ℕ} {S T : Finset Ordinal.{0}} {a b h : Ordinal.{0}}
    (hh : j ≤ finitePart h) (heq : ∀ c, c < h → (c ∈ S ↔ c ∈ T))
    (hk : key j S a = key j T b) (ha : key j S a < h) : gapStart j S a = gapStart j T b := by
  have go (S T : Finset Ordinal.{0}) (a b : Ordinal.{0}) (heq : ∀ c, c < h → (c ∈ S ↔ c ∈ T))
      (hk : key j S a = key j T b) (ha : key j S a < h) : gapStart j S a ≤ gapStart j T b :=
    Finset.sup_le fun c hc => by
      split_ifs with hca
      · obtain ⟨d, hd, _, hkd, hbd, _⟩ := low_group_transfer hh heq hc (hca.trans ha)
        rw [hbd]; exact block_lt_gapStart hd (by rwa [← hkd, ← hk])
      · exact Nat.zero_le _
  exact le_antisymm (go S T a b heq hk ha) (go T S b a (fun c hc => (heq c hc).symm) hk.symm (hk ▸ ha))

private def prefixEnd (j : ℕ) (S : Finset Ordinal.{0}) (h : Ordinal.{0}) : ℕ :=
  S.sup fun a => if key j S a < h then block j S a + 1 else 0

private theorem block_lt_prefixEnd {j : ℕ} {S : Finset Ordinal.{0}} {a h : Ordinal.{0}}
    (ha : a ∈ S) (hk : key j S a < h) : block j S a < prefixEnd j S h :=
  Finset.le_sup_of_le (f := fun b => if key j S b < h then block j S b + 1 else 0) ha
    (by simp only [ite_eq_left hk, le_refl])

private theorem prefixEnd_congr {j : ℕ} {S T : Finset Ordinal.{0}} {h : Ordinal.{0}}
    (hh : j ≤ finitePart h) (heq : ∀ b, b < h → (b ∈ S ↔ b ∈ T)) :
    prefixEnd j S h = prefixEnd j T h := by
  have go (S T : Finset Ordinal.{0}) (heq : ∀ b, b < h → (b ∈ S ↔ b ∈ T)) :
      prefixEnd j S h ≤ prefixEnd j T h := Finset.sup_le fun a ha => by
    split_ifs with hk
    · obtain ⟨b, hb, _, hkb, hbb, _⟩ := low_group_transfer hh heq ha hk
      rw [hbb]; exact block_lt_prefixEnd hb (hkb ▸ hk)
    · exact Nat.zero_le _
  exact le_antisymm (go S T heq) (go T S fun b hb => (heq b hb).symm)

private theorem prefixEnd_le_gapStart {j : ℕ} {S : Finset Ordinal.{0}} {a h : Ordinal.{0}}
    (ha : h ≤ key j S a) : prefixEnd j S h ≤ gapStart j S a :=
  Finset.sup_le fun b hb => by split_ifs with hbh; exacts [block_lt_gapStart hb (hbh.trans_le ha), Nat.zero_le _]

private theorem step_of_lt_prefix {n k : ℕ} {C x : ExtOrd} (hn : n ≤ k)
    (hx : x < ofOrd (Ordinal.omega0 * n)) : stepShifter k ⊥ C x = ⊥ := by
  by_cases hb : x = ⊥
  · rw [hb]; rfl
  · exact stepShifter_of_lt hb (hx.trans_le (ofOrd_le_ofOrd.mpr (by gcongr)))

private theorem decode_eq_before_prefix {j : ℕ} {S T : Finset Ordinal.{0}} {h : Ordinal.{0}}
    (G : Finset ExtOrd) (C C' : ExtOrd) (hh : j ≤ finitePart h)
    (heq : ∀ b, b < h → (b ∈ S ↔ b ∈ T)) {x : ExtOrd} (hx : x < ofOrd (Ordinal.omega0 * prefixEnd j S h)) :
    decode j S G C x = decode j T G C' x := by
  have go (S T : Finset Ordinal.{0}) (C C' : ExtOrd) (heq : ∀ b, b < h → (b ∈ S ↔ b ∈ T))
      (hx : x < ofOrd (Ordinal.omega0 * prefixEnd j S h)) : decode j S G C x ≤ decode j T G C' x := by
    refine max_le (Finset.sup_le fun a ha => ?_) (max_le (Finset.sup_le fun a ha => ?_) ?_)
    · by_cases hk : key j S a < h
      · obtain ⟨b, hb, _, _, _, hp⟩ := low_group_transfer hh heq ha hk
        rw [hp]; exact (Finset.le_sup (f := fun b => piece j T b x) hb).trans (le_max_left _ _)
      · have hn := (prefixEnd_le_gapStart (le_of_not_gt hk)).trans (gapStart_le j S a)
        have hlt : x < ofOrd (Ordinal.omega0 * block j S a) := hx.trans_le (ofOrd_le_ofOrd.mpr (by gcongr))
        have hp : piece j S a x = ⊥ := by
          rcases ExtOrd.cases x with rfl | rfl | ⟨b, rfl⟩
          · unfold piece; split_ifs <;> rfl
          · exact (not_lt_of_ge le_top hlt).elim
          · unfold piece; split_ifs
            · rw [FiniteOrbitEmbedding.ray_ofOrd, ite_eq_left ((limitPart_le b).trans_lt (ofOrd_lt_ofOrd.mp hlt))]
            · exact stepShifter_of_lt (ofOrd_ne_bot _) hlt
        rw [hp]; exact bot_le
    · by_cases hk : key j S a < h
      · obtain ⟨b, hb, _, hkb, _, _⟩ := low_group_transfer hh heq ha hk
        have hg : gap j S G a = gap j T G b := by unfold gap; rw [gapStart_congr hh heq hkb hk, hkb]
        rw [hg]; exact (Finset.le_sup (f := fun b => gap j T G b x) hb).trans ((le_max_left _ _).trans (le_max_right _ _))
      · rw [gap, step_of_lt_prefix (prefixEnd_le_gapStart (le_of_not_gt hk)) hx]; exact bot_le
    · rw [step_of_lt_prefix (Finset.sup_le fun a ha => by
        split_ifs; exacts [Nat.succ_le_succ (Finset.le_sup (f := block j S) ha), Nat.zero_le _]) hx]
      exact bot_le
  exact le_antisymm (go S T C C' heq hx)
    (go T S C' C (fun b hb => (heq b hb).symm) (by rwa [prefixEnd_congr hh fun b hb => (heq b hb).symm]))

private theorem decode_prefix_reaches {j : ℕ} {S : Finset Ordinal.{0}} {G : Finset ExtOrd} {C : ExtOrd}
    {h : Ordinal.{0}} (hG : ∀ z ∈ G, SelfVis j z) (hC : SelfVis j C) (hhG : ofOrd h ∈ G)
    (hupper : ∃ a ∈ S, h ≤ a) : ofOrd h ≤ decode j S G C (ofOrd (Ordinal.omega0 * prefixEnd j S h)) := by
  obtain ⟨a, ha, hha⟩ := hupper
  by_cases hk : key j S a < h
  · exact (ofOrd_le_ofOrd.mpr hha).trans <| (decode_encode ha).symm.trans_le <|
      (decode_witness hG hC).mono (ofOrd_lt_ofOrd.mpr (code_add_lt_mul (Nat.cast_lt.mpr (block_lt_prefixEnd ha hk)) _)).le
  · obtain ⟨b, hb, hmin⟩ := (S.filter fun b => h ≤ key j S b).exists_min_image (key j S)
      ⟨a, Finset.mem_filter.mpr ⟨ha, le_of_not_gt hk⟩⟩
    obtain ⟨hbS, hhb⟩ := Finset.mem_filter.mp hb
    have hgs : gapStart j S b = prefixEnd j S h :=
      le_antisymm (Finset.sup_le fun c hc => by
        split_ifs with hcb
        · refine block_lt_prefixEnd hc ?_
          by_contra hn; exact not_lt_of_ge (hmin c (Finset.mem_filter.mpr ⟨hc, le_of_not_gt hn⟩)) hcb
        · exact Nat.zero_le _) (prefixEnd_le_gapStart hhb)
    exact decode_gap_reaches hbS hhG (ofOrd_le_ofOrd.mpr hhb) (hgs ▸ le_rfl)

theorem block_le_twice_card {j : ℕ} {S : Finset Ordinal.{0}} {a : Ordinal.{0}} (ha : a ∈ S) :
    block j S a ≤ 2 * S.card := by
  have := rank_lt_card (j := j) ha; unfold block; split_ifs <;> omega

private theorem exists_source_cut {j : ℕ} {S : Finset Ordinal.{0}} {G : Finset ExtOrd} {C : ExtOrd}
    {h : Ordinal.{0}} (hG : ∀ z ∈ G, SelfVis j z) (hhG : ofOrd h ∈ G) (hhC : ofOrd h ≤ C) :
    ∃ b ≤ 2 * S.card + 1, ofOrd h ≤ decode j S G C (ofOrd (Ordinal.omega0 * b + j)) ∧
      ∀ a ∈ S, h ≤ a → ofOrd (Ordinal.omega0 * b + j) ≤ encode j S a := by
  let U := S.filter fun a => h ≤ a
  by_cases hU : U.Nonempty
  · obtain ⟨a, haU, hmin⟩ := U.exists_min_image id hU
    obtain ⟨ha, hha⟩ := Finset.mem_filter.mp haU
    have hmincode (b : Ordinal.{0}) (hb : b ∈ S) (hhb : h ≤ b) : encode j S a ≤ encode j S b :=
      (encode_strictMonoOn j S).monotoneOn ha hb (hmin b (Finset.mem_filter.mpr ⟨hb, hhb⟩))
    by_cases hv : j ≤ finitePart a
    · have he : encode j S a = ofOrd (Ordinal.omega0 * block j S a + j) := by
        rw [encode, show offset j S a = j by unfold offset; split_ifs with ho; exacts [le_antisymm ho.1 hv, rfl]]
      exact ⟨block j S a, (block_le_twice_card ha).trans (Nat.le_succ _),
        by rw [← he, decode_encode ha]; exact ofOrd_le_ofOrd.mpr hha, fun b hb hhb => he ▸ hmincode b hb hhb⟩
    · have ho := orbit_of_invisible ha (lt_of_not_ge hv)
      have hfloor : h ≤ key j S a := by
        simp only [key, ite_eq_left ho]; by_contra hl
        exact not_lt_of_ge hha (invisible_lt_cut (lt_of_not_ge hv) (selfVis_ofOrd_iff.mp (hG _ hhG)) (not_le.mp hl))
      have hglt : gapStart j S a < block j S a := by
        have hg : gapStart j S a ≤ 2 * rank j S a + 1 := Finset.sup_le fun b hb => by
          split_ifs with hk
          · have := rank_lt_of_key_lt hb hk; unfold block; split_ifs <;> omega
          · omega
        simp only [block, ite_eq_left ho]; omega
      exact ⟨gapStart j S a, ((gapStart_le j S a).trans (block_le_twice_card ha)).trans (Nat.le_succ _),
        decode_gap_reaches ha hhG (ofOrd_le_ofOrd.mpr hfloor) (ofOrd_le_ofOrd.mpr le_self_add),
        fun b hb hhb => (ofOrd_le_ofOrd.mpr ((code_add_lt_mul (Nat.cast_lt.mpr hglt) _).le.trans le_self_add)).trans
          (hmincode b hb hhb)⟩
  · exact ⟨tailStart j S, Nat.succ_le_succ (Finset.sup_le fun _ ha => block_le_twice_card ha),
      hhC.trans (decode_tail (ofOrd_le_ofOrd.mpr le_self_add)),
      fun a ha hha => (hU ⟨a, Finset.mem_filter.mpr ⟨ha, hha⟩⟩).elim⟩

def sourceGrid (j n : ℕ) : Finset ExtOrd :=
  insert ⊥ ((Finset.range (2 * n + 2)).image fun b : ℕ => ofOrd (Ordinal.omega0 * b + j))

theorem sourceGrid_bot (j n : ℕ) : ⊥ ∈ sourceGrid j n := Finset.mem_insert_self _ _

theorem sourceGrid_endpoint {j n b : ℕ} (hb : b ≤ 2 * n + 1) :
    ofOrd (Ordinal.omega0 * b + j) ∈ sourceGrid j n :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr (by omega), rfl⟩)

theorem sourceGrid_visible {j n : ℕ} {e : ExtOrd} (he : e ∈ sourceGrid j n) : SelfVis j e := by
  rcases Finset.mem_insert.mp he with rfl | he
  · exact selfVis_bot j
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
    exact selfVis_ofOrd_iff.mpr (by simp only [finitePart_mul_add, le_refl])

section Profile
variable {X : Type*} [Fintype X]

theorem decode_reserved_ceiling {j : ℕ} {p : X → ExtOrd} {G : Finset ExtOrd} {C : ExtOrd}
    (hC : SelfVis j C) (hpC : ∀ d, p d ≤ C) :
    decode j (values p) G C (ofOrd (Ordinal.omega0 * (2 * Fintype.card X + 1 : ℕ) + j)) = C := by
  have ht : tailStart j (values p) ≤ 2 * Fintype.card X + 1 :=
    Nat.succ_le_succ (Finset.sup_le fun _ ha => (block_le_twice_card ha).trans (Nat.mul_le_mul_left 2 (values_card_le p)))
  exact le_antisymm (decode_le hC (fun _ ha => let ⟨d, hd⟩ := mem_values.mp ha; hd ▸ hpC d) _)
    (decode_tail (ofOrd_le_ofOrd.mpr ((by gcongr : Ordinal.omega0 * tailStart j (values p) ≤ _).trans le_self_add)))

theorem exists_common_cut {j : ℕ} {p q : X → ExtOrd} {G : Finset ExtOrd} {C C' h : ExtOrd}
    (hG : ∀ z ∈ G, SelfVis j z) (hC : SelfVis j C) (hC' : SelfVis j C')
    (hhG : h ∈ G) (hhC : h ≤ C) (hhC' : h ≤ C') (hp : ∀ d, p d ≠ ⊤) (hq : ∀ d, q d ≠ ⊤)
    (hpq : ∀ d, min (p d) h = min (q d) h) :
    ∃ e ∈ sourceGrid j (Fintype.card X),
      (∀ d, min (PairedSlotEncoding.normalize j p d) e = min (PairedSlotEncoding.normalize j q d) e) ∧
      h ≤ decode j (values p) G C e ∧ h ≤ decode j (values q) G C' e ∧
      (∀ x, min (decode j (values p) G C x) h = min (decode j (values q) G C' x) h) := by
  rcases ExtOrd.cases h with rfl | rfl | ⟨h, rfl⟩
  · exact ⟨⊥, sourceGrid_bot _ _, fun _ => by simp, bot_le, bot_le, fun _ => by simp⟩
  · obtain rfl : p = q := funext fun d => by simpa only [min_top_right] using hpq d
    obtain rfl : C = ⊤ := top_le_iff.mp hhC
    obtain rfl : C' = ⊤ := top_le_iff.mp hhC'
    refine ⟨ofOrd (Ordinal.omega0 * (2 * Fintype.card X + 1 : ℕ) + j), sourceGrid_endpoint le_rfl,
      fun _ => rfl, ?_, ?_, fun _ => rfl⟩ <;>
      rw [decode_reserved_ceiling (show SelfVis j ⊤ from rfl) fun _ => le_top]
  · have hcompare (x : ExtOrd) : min (decode j (values p) G C x) (ofOrd h) =
        min (decode j (values q) G C' x) (ofOrd h) := by
      by_cases hhigh : ∃ d, ofOrd h ≤ p d
      · obtain ⟨d, hd⟩ := hhigh
        have hqd : ofOrd h ≤ q d := (min_eq_right hd ▸ hpq d).trans_le (min_le_left _ _)
        have upper (v : X → ExtOrd) (hv : ∀ d, v d ≠ ⊤) (hd : ofOrd h ≤ v d) : ∃ a ∈ values v, h ≤ a := by
          rcases ExtOrd.cases (v d) with hb | ht | ⟨a, ha⟩
          · exact (not_ofOrd_le_bot h (hb ▸ hd)).elim
          · exact (hv d ht).elim
          · exact ⟨a, mem_values.mpr ⟨d, ha⟩, ofOrd_le_ofOrd.mp (ha ▸ hd)⟩
        have hh := selfVis_ofOrd_iff.mp (hG _ hhG)
        have heq := values_prefix hpq
        by_cases hx : x < ofOrd (Ordinal.omega0 * prefixEnd j (values p) h)
        · rw [decode_eq_before_prefix G C C' hh heq hx]
        · have hp' := decode_prefix_reaches hG hC hhG (upper p hp hd)
          have hq' := prefixEnd_congr hh heq ▸ decode_prefix_reaches hG hC' hhG (upper q hq hqd)
          rw [min_eq_right (hp'.trans ((decode_witness hG hC).mono (le_of_not_gt hx))),
            min_eq_right (hq'.trans ((decode_witness hG hC').mono (le_of_not_gt hx)))]
      · obtain rfl : p = q := funext fun d => eq_of_cap_eq_lt (hpq d) (lt_of_not_ge fun hd => hhigh ⟨d, hd⟩)
        have hs : min (stepShifter (tailStart j (values p)) ⊥ C x) (ofOrd h) =
            min (stepShifter (tailStart j (values p)) ⊥ C' x) (ofOrd h) := by
          have hCC' : min C (ofOrd h) = min C' (ofOrd h) := by rw [min_eq_right hhC, min_eq_right hhC']
          rcases ExtOrd.cases x with rfl | rfl | ⟨b, rfl⟩
          · rfl
          · exact hCC'
          · change min (if _ then _ else _) _ = min (if _ then _ else _) _; split_ifs <;> first | rfl | exact hCC'
        simp only [decode, min_max_distrib_right, hs]
    obtain ⟨b, hb, hread, hupper⟩ := exists_source_cut (S := values p) hG hhG hhC
    obtain ⟨c, hc, hread', hupper'⟩ := exists_source_cut (S := values q) hG hhG hhC'
    let e := ofOrd (Ordinal.omega0 * min b c + j)
    have he₁ : e ≤ ofOrd (Ordinal.omega0 * b + j) := ofOrd_le_ofOrd.mpr (by gcongr; exact min_le_left b c)
    have he₂ : e ≤ ofOrd (Ordinal.omega0 * c + j) := ofOrd_le_ofOrd.mpr (by gcongr; exact min_le_right b c)
    have both : ofOrd h ≤ decode j (values p) G C e ∧ ofOrd h ≤ decode j (values q) G C' e := by
      have he := hcompare e
      rcases le_total b c with hbc | hcb
      · have hpr : ofOrd h ≤ decode j (values p) G C e := by simpa only [e, min_eq_left hbc] using hread
        rw [min_eq_right hpr] at he; exact ⟨hpr, he.trans_le (min_le_left _ _)⟩
      · have hqr : ofOrd h ≤ decode j (values q) G C' e := by simpa only [e, min_eq_right hcb] using hread'
        rw [min_eq_right hqr] at he; exact ⟨he.symm.trans_le (min_le_left _ _), hqr⟩
    refine ⟨e, sourceGrid_endpoint (by have := values_card_le p; omega), fun d => ?_, both.1, both.2, hcompare⟩
    by_cases hd : p d < ofOrd h
    · rw [normalize_prefix (selfVis_ofOrd_iff.mp (hG _ hhG)) hpq d hd]
    · have hpd := le_of_not_gt hd
      have hqd : ofOrd h ≤ q d := (min_eq_right hpd ▸ hpq d).trans_le (min_le_left _ _)
      have upper (v : X → ExtOrd) (hv : ∀ d, v d ≠ ⊤) {k : ℕ} (hk : e ≤ ofOrd (Ordinal.omega0 * k + j))
          (hu : ∀ a ∈ values v, h ≤ a → ofOrd (Ordinal.omega0 * k + j) ≤ encode j (values v) a)
          (hd : ofOrd h ≤ v d) : e ≤ PairedSlotEncoding.normalize j v d := by
        rcases ExtOrd.cases (v d) with hb | ht | ⟨a, ha⟩
        · exact (not_ofOrd_le_bot h (hb ▸ hd)).elim
        · exact (hv d ht).elim
        · rw [normalize_ofOrd ha]; exact hk.trans (hu a (mem_values.mpr ⟨d, ha⟩) (ofOrd_le_ofOrd.mp (ha ▸ hd)))
      rw [min_eq_right (upper p hp he₁ hupper hpd), min_eq_right (upper q hq he₂ hupper' hqd)]

def largestCommonCut (j : ℕ) (p q : X → ExtOrd) : ExtOrd :=
  ((sourceGrid j (Fintype.card X)).filter fun e =>
    ∀ d, min (PairedSlotEncoding.normalize j p d) e = min (PairedSlotEncoding.normalize j q d) e).sup id

theorem largestCommonCut_spec {j : ℕ} {p q : X → ExtOrd} {G : Finset ExtOrd} {C C' h : ExtOrd}
    (hG : ∀ z ∈ G, SelfVis j z) (hC : SelfVis j C) (hC' : SelfVis j C')
    (hhG : h ∈ G) (hhC : h ≤ C) (hhC' : h ≤ C') (hp : ∀ d, p d ≠ ⊤) (hq : ∀ d, q d ≠ ⊤)
    (hpq : ∀ d, min (p d) h = min (q d) h) :
    let e := largestCommonCut j p q
    e ∈ sourceGrid j (Fintype.card X) ∧ SelfVis j e ∧
      (∀ d, min (PairedSlotEncoding.normalize j p d) e = min (PairedSlotEncoding.normalize j q d) e) ∧
      h ≤ decode j (values p) G C e ∧ h ≤ decode j (values q) G C' e ∧
      (∀ x, min (decode j (values p) G C x) h = min (decode j (values q) G C' x) h) := by
  let A := (sourceGrid j (Fintype.card X)).filter fun e =>
    ∀ d, min (PairedSlotEncoding.normalize j p d) e = min (PairedSlotEncoding.normalize j q d) e
  obtain ⟨e, heA, he⟩ := Finset.sup_mem_of_nonempty (f := id) (s := A)
    ⟨⊥, Finset.mem_filter.mpr ⟨sourceGrid_bot _ _, fun _ => by simp⟩⟩
  change e = largestCommonCut j p q at he
  obtain ⟨heG, hagree⟩ := Finset.mem_filter.mp (he ▸ heA)
  obtain ⟨c, hcG, hc, hread, hread', hcompare⟩ := exists_common_cut hG hC hC' hhG hhC hhC' hp hq hpq
  have hce : c ≤ largestCommonCut j p q := Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hcG, hc⟩)
  exact ⟨heG, sourceGrid_visible heG, hagree, hread.trans ((decode_witness hG hC).mono hce),
    hread'.trans ((decode_witness hG hC').mono hce), hcompare⟩

end Profile
end
end VaughtConjecture.Knight.PairedSlotComparison
