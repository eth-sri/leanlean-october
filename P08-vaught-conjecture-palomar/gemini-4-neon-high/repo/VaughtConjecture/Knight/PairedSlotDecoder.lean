module

public import VaughtConjecture.Knight.PairedSlotEncoding
public import VaughtConjecture.Knight.FiniteOrbitEmbedding
public import VaughtConjecture.Knight.RightFilledGap

@[expose] public section

namespace VaughtConjecture.Knight.PairedSlotDecoder
open Transform Value ExtOrd PairedSlotEncoding
open scoped Classical
noncomputable section

private theorem stepShifter_cases (n : ℕ) (c x : ExtOrd) :
    stepShifter n ⊥ c x = ⊥ ∨ stepShifter n ⊥ c x = c := by
  rcases ExtOrd.cases x with rfl | rfl | ⟨b, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · change (if _ then _ else _) = _ ∨ (if _ then _ else _) = _; split_ifs <;> simp

theorem step_zero_le (n : ℕ) (c x : ExtOrd) : stepShifter n ⊥ c x ≤ c :=
  (stepShifter_cases n c x).elim (fun h => h.symm ▸ bot_le) le_of_eq

def piece (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : ExtOrd → ExtOrd :=
  if Orbit j S a then FiniteOrbitEmbedding.ray j (Ordinal.omega0 * block j S a) (limitPart a)
  else stepShifter (block j S a) ⊥ (ofOrd a)

private theorem piece_witness {j : ℕ} {S : Finset Ordinal.{0}} {a : Ordinal.{0}}
    (ha : a ∈ S) : Witness (gTop j) (piece j S a) := by
  unfold piece; split_ifs with ho
  · exact (FiniteOrbitEmbedding.ray_step j (limitPart_idem a)).normalizedWitness
  · exact Witness.stepLimit j _ bot_le (selfVis_bot j)
      (selfVis_ofOrd_iff.mpr (by by_contra hn; exact ho (orbit_of_invisible ha (not_le.mp hn))))

theorem piece_le (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) (x : ExtOrd) :
    piece j S a x ≤ ofOrd (ceiling j S a) := by
  unfold piece ceiling; split_ifs
  · exact FiniteOrbitEmbedding.ray_le _ _ _ _
  · exact step_zero_le _ _ _

theorem piece_at {j : ℕ} {S : Finset Ordinal.{0}} {a b : Ordinal.{0}}
    (ha : a ∈ S) (hb : b ∈ S) (hk : key j S a = key j S b) :
    piece j S a (encode j S b) = ofOrd b := by
  have hblock := block_eq_of_key_eq ha hb hk
  have ho := orbit_iff_of_key_eq ha hb hk
  by_cases hoa : Orbit j S a
  · have hob := ho.mp hoa
    have hl : limitPart a = limitPart b := by simpa only [key, ite_eq_left hoa, ite_eq_left hob] using hk
    simp only [piece, ite_eq_left hoa, encode, offset, ite_eq_left hob, hblock]
    rw [FiniteOrbitEmbedding.ray_at j (limitPart_mul_nat _) hob.1, hl, limitPart_add_finitePart]
  · have hob : ¬ Orbit j S b := fun h => hoa (ho.mpr h)
    have hab : a = b := by simpa only [key, ite_eq_right hoa, ite_eq_right hob] using hk
    simp only [piece, ite_eq_right hoa, hab, ite_eq_right hob]
    exact stepShifter_of_ge (ofOrd_le_ofOrd.mpr le_self_add)

theorem piece_before {j : ℕ} {S : Finset Ordinal.{0}} {a b : Ordinal.{0}}
    (ha : a ∈ S) (hk : key j S a < key j S b) : piece j S b (encode j S a) = ⊥ := by
  have hbo : (block j S a : Ordinal.{0}) < block j S b := Nat.cast_lt.mpr (block_lt_of_key_lt ha hk)
  unfold piece; split_ifs
  · rw [encode, FiniteOrbitEmbedding.ray_ofOrd, limitPart_mul_add,
      ite_eq_left (by simpa only [Nat.cast_zero, add_zero] using code_add_lt_mul hbo 0)]
  · exact stepShifter_of_lt (ofOrd_ne_bot _) (ofOrd_lt_ofOrd.mpr (code_add_lt_mul hbo _))

def occupied (j : ℕ) (S : Finset Ordinal.{0}) (x : ExtOrd) : ExtOrd :=
  S.sup fun a => piece j S a x

theorem occupied_witness (j : ℕ) (S : Finset Ordinal.{0}) : Witness (gTop j) (occupied j S) :=
  Witness.finset_sup (MixedGradeInterpolation.zero_witness j) S fun _ ha => piece_witness ha

theorem occupied_encode {j : ℕ} {S : Finset Ordinal.{0}} {a : Ordinal.{0}} (ha : a ∈ S) :
    occupied j S (encode j S a) = ofOrd a :=
  le_antisymm (Finset.sup_le fun b hb => by
    rcases lt_trichotomy (key j S b) (key j S a) with hk | hk | hk
    · exact (piece_le j S b _).trans (ofOrd_le_ofOrd.mpr (ceiling_le_of_key_lt hk))
    · exact (piece_at hb ha hk).le
    · rw [piece_before ha hk]; exact bot_le)
    (piece_at ha ha rfl ▸ Finset.le_sup (f := fun b => piece j S b (encode j S a)) ha)

def gapStart (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) : ℕ :=
  S.sup fun b => if key j S b < key j S a then block j S b + 1 else 0

theorem gapStart_le (j : ℕ) (S : Finset Ordinal.{0}) (a : Ordinal.{0}) :
    gapStart j S a ≤ block j S a :=
  Finset.sup_le fun b hb => by split_ifs with hk; exacts [block_lt_of_key_lt hb hk, Nat.zero_le _]

theorem block_lt_gapStart {j : ℕ} {S : Finset Ordinal.{0}} {a b : Ordinal.{0}}
    (ha : a ∈ S) (hk : key j S a < key j S b) : block j S a < gapStart j S b :=
  Finset.le_sup_of_le (f := fun c => if key j S c < key j S b then block j S c + 1 else 0) ha
    (by simp only [ite_eq_left hk, le_refl])

def gap (j : ℕ) (S : Finset Ordinal.{0}) (G : Finset ExtOrd) (a : Ordinal.{0}) : ExtOrd → ExtOrd :=
  stepShifter (gapStart j S a) ⊥ (RightFilledGap.floor G (ofOrd (key j S a)))

def tailStart (j : ℕ) (S : Finset Ordinal.{0}) : ℕ := S.sup (block j S) + 1

def decode (j : ℕ) (S : Finset Ordinal.{0}) (G : Finset ExtOrd) (C x : ExtOrd) : ExtOrd :=
  max (occupied j S x) (max (S.sup fun a => gap j S G a x) (stepShifter (tailStart j S) ⊥ C x))

theorem decode_witness {j : ℕ} {S : Finset Ordinal.{0}} {G : Finset ExtOrd} {C : ExtOrd}
    (hG : ∀ z ∈ G, SelfVis j z) (hC : SelfVis j C) : Witness (gTop j) (decode j S G C) :=
  (occupied_witness j S).max
    ((Witness.finset_sup (MixedGradeInterpolation.zero_witness j) S fun a _ =>
      Witness.stepLimit j _ bot_le (selfVis_bot j) <|
        (RightFilledGap.floor_eq_bot_or_mem G _).elim (fun h => h ▸ selfVis_bot j) (hG _)).max
      (Witness.stepLimit j _ bot_le (selfVis_bot j) hC))

theorem decode_encode {j : ℕ} {S : Finset Ordinal.{0}} {G : Finset ExtOrd} {C : ExtOrd}
    {a : Ordinal.{0}} (ha : a ∈ S) : decode j S G C (encode j S a) = ofOrd a := by
  have htail : stepShifter (tailStart j S) ⊥ C (encode j S a) = ⊥ :=
    stepShifter_of_lt (ofOrd_ne_bot _) (ofOrd_lt_ofOrd.mpr
      (code_add_lt_mul (Nat.cast_lt.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := block j S) ha))) _))
  rw [decode, occupied_encode ha, htail, max_eq_left bot_le]
  refine max_eq_left (Finset.sup_le fun b _ => ?_)
  by_cases hk : key j S b ≤ key j S a
  · exact (step_zero_le _ _ _).trans ((RightFilledGap.floor_le _ _).trans (ofOrd_le_ofOrd.mpr (hk.trans (key_le j S a))))
  · rw [gap, encode, stepShifter_of_lt (ofOrd_ne_bot _) (ofOrd_lt_ofOrd.mpr
      (code_add_lt_mul (Nat.cast_lt.mpr (block_lt_gapStart ha (not_le.mp hk))) _))]
    exact bot_le

theorem decode_gap_reaches {j : ℕ} {S : Finset Ordinal.{0}} {G : Finset ExtOrd}
    {C x h : ExtOrd} {a : Ordinal.{0}} (ha : a ∈ S) (hh : h ∈ G) (hfloor : h ≤ ofOrd (key j S a))
    (hx : ofOrd (Ordinal.omega0 * gapStart j S a) ≤ x) : h ≤ decode j S G C x :=
  (by rw [gap, stepShifter_of_ge hx]; exact RightFilledGap.le_floor hh hfloor : h ≤ gap j S G a x).trans
    ((Finset.le_sup (f := fun b => gap j S G b x) ha).trans ((le_max_left _ _).trans (le_max_right _ _)))

theorem decode_tail {j : ℕ} {S : Finset Ordinal.{0}} {G : Finset ExtOrd} {C x : ExtOrd}
    (hx : ofOrd (Ordinal.omega0 * tailStart j S) ≤ x) : C ≤ decode j S G C x := by
  rw [decode, stepShifter_of_ge (c₀ := (⊥ : ExtOrd)) (c₁ := C) hx]
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem ceiling_eq_replace {j : ℕ} {S : Finset Ordinal.{0}} {a : Ordinal.{0}} (ha : a ∈ S) :
    ofOrd (ceiling j S a) = extVisibilityReplace (ofOrd a) j j := by
  by_cases hf : finitePart a < j
  · simp only [ceiling, ite_eq_left (orbit_of_invisible ha hf), extVisibilityReplace_of_finitePart_lt hf]
  · rw [extVisibilityReplace_of_le_finitePart (not_lt.mp hf)]
    unfold ceiling; split_ifs with ho
    · rw [← le_antisymm ho.1 (not_lt.mp hf), limitPart_add_finitePart]
    · rfl

theorem decode_le {j : ℕ} {S : Finset Ordinal.{0}} {G : Finset ExtOrd} {C : ExtOrd}
    (hC : SelfVis j C) (hS : ∀ a ∈ S, ofOrd a ≤ C) (x : ExtOrd) : decode j S G C x ≤ C :=
  max_le (Finset.sup_le fun a ha => (piece_le j S a x).trans
    (ceiling_eq_replace ha ▸ extVisibilityReplace_le_of_le_selfVis le_rfl hC (hS a ha)))
    (max_le (Finset.sup_le fun a ha => (step_zero_le _ _ _).trans
      ((RightFilledGap.floor_le _ _).trans ((ofOrd_le_ofOrd.mpr (key_le j S a)).trans (hS a ha))))
      (step_zero_le _ _ _))

section Profile
variable {X : Type*} [Fintype X]

theorem decode_normalize {j : ℕ} {p : X → ExtOrd} {G : Finset ExtOrd} {C : ExtOrd}
    (hG : ∀ z ∈ G, SelfVis j z) (hC : SelfVis j C) (hp : ∀ d, p d ≠ ⊤) (d : X) :
    decode j (values p) G C (PairedSlotEncoding.normalize j p d) = p d := by
  rcases ExtOrd.cases (p d) with hb | ht | ⟨a, ha⟩
  · simpa only [PairedSlotEncoding.normalize, hb] using (decode_witness hG hC).bot
  · exact (hp d ht).elim
  · rw [normalize_ofOrd ha, ha]; exact decode_encode (mem_values.mpr ⟨d, ha⟩)

omit [Fintype X] in
private theorem supported_max {K : ℕ} {G : Set ExtOrd} {p : X → ExtOrd} {a b : ExtOrd}
    (ha : OrbitPrefixSupport.Supported K G p a) (hb : OrbitPrefixSupport.Supported K G p b) :
    OrbitPrefixSupport.Supported K G p (max a b) :=
  (le_total a b).elim (fun h => by rwa [max_eq_right h]) (fun h => by rwa [max_eq_left h])

omit [Fintype X] in
private theorem supported_step {K n : ℕ} {G : Set ExtOrd} {p : X → ExtOrd} {c x : ExtOrd}
    (hc : OrbitPrefixSupport.Supported K G p c) :
    OrbitPrefixSupport.Supported K G p (stepShifter n ⊥ c x) :=
  (stepShifter_cases n c x).elim Or.inl (fun h => h.symm ▸ hc)

theorem decode_supported {j K : ℕ} {p : X → ExtOrd} {G : Finset ExtOrd} {C : ExtOrd}
    (hj : j ≤ K) (hC : C ∈ G) (x : ExtOrd) :
    OrbitPrefixSupport.Supported K (G : Set ExtOrd) p (decode j (values p) G C x) := by
  refine supported_max (Finset.sup_induction (Or.inl rfl) (fun _ ha _ hb => supported_max ha hb) fun a ha => ?_)
    (supported_max (Finset.sup_induction (Or.inl rfl) (fun _ ha _ hb => supported_max ha hb) fun a _ =>
      supported_step ((RightFilledGap.floor_eq_bot_or_mem G _).elim Or.inl (Or.inr ∘ Or.inl)))
      (supported_step (Or.inr (Or.inl hC))))
  unfold piece; split_ifs with ho
  · obtain ⟨b, hb, hbj, hba⟩ := ho.2
    obtain ⟨d, hd⟩ := mem_values.mp hb
    have hs (i : ℕ) (hi : i ≤ j) : OrbitPrefixSupport.Supported K (G : Set ExtOrd) p (ofOrd (limitPart a + i)) :=
      Or.inr (Or.inr ⟨d, i, hi.trans hj, by rw [hd, extVisibilityReplace_of_finitePart_lt (hbj.trans_le hj), hba]⟩)
    rcases ExtOrd.cases x with rfl | rfl | ⟨c, rfl⟩
    · exact Or.inl rfl
    · exact hs j le_rfl
    · rw [FiniteOrbitEmbedding.ray_ofOrd]; split_ifs
      · exact Or.inl rfl
      · exact hs _ (min_le_right _ _)
      · exact hs j le_rfl
  · obtain ⟨d, hd⟩ := mem_values.mp ha
    refine supported_step ?_
    by_cases hk : finitePart a < K
    · exact Or.inr (Or.inr ⟨d, finitePart a, hk.le, by
        rw [hd, extVisibilityReplace_of_finitePart_lt hk, limitPart_add_finitePart]⟩)
    · exact Or.inr (Or.inr ⟨d, K, le_rfl, by rw [hd, extVisibilityReplace_of_le_finitePart (not_lt.mp hk)]⟩)

end Profile
end
end VaughtConjecture.Knight.PairedSlotDecoder
