module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Contracts
public import ThreeSumApsp.Sec3.Theorem21a.ChanHe.Recursion
public import ThreeSumApsp.Spec.Sec3.Theorem21a.NodeArray
public import ThreeSumApsp.Spec.Sec3.Theorem21a.Passes

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec.ChanHeArray Finset

variable {lim : Limits} {P : Program}

def residBody (pEmod : ℕ) : Stmt :=
  .for 6 (v 0) (.call pEmod [v 2 *' M (v 1 +' v 6), v 3, v 5] 7 ;; .store (v 4 +' v 6) (v 7))

theorem resid_spec {p pEmod : ℕ} (hP : P[p]? = some (residBody pEmod))
    (hEmod : EmodSpec lim P pEmod) : ResidSpec lim P p := by
  intro d fr V Mo s key sg L μ hM hsg hL hseg hs hkey hap hok
  refine ⟨_, hP, ?_⟩
  have hokE : (emodNeed V Mo).Ok lim fr (d + 1) := by
    refine hok.mono ?_ le_rfl le_rfl
    have : 1 ≤ (L.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc 4 * V + 4 * Mo + 16 ≤ 64 * 1 * (Mo + 1) * (V + 1) := by nlinarith [Nat.zero_le (V * Mo)]
      _ ≤ 64 * (L.length + 1) ^ 2 * (Mo + 1) * (V + 1) := by gcongr
  have hw := hok.space; have hcells := hok.cells; have hdepth := hok.depth; have hword := hokE.word
  simp only [residNeed, emodNeed] at hword hdepth
  refine Ends.forShape (fun i (r : ℤ) μ' => ⟨frame [L.length, s, sg, Mo, key, fr, i, r], μ'⟩)
    (fun i μ' => (∀ j (hj : j < L.length), j < i → μ' (key + j) = (sg * L[j]) % (Mo : ℤ)) ∧
      KeptBut μ μ' fr key L.length) L.length (tEmod V + 15) 0
    ⟨fun _ _ hj => absurd hj (by omega), .refl⟩ ?_ ?_
    (first := by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl)
    (hT := by simp [tResid]; ring_nf; omega)
  · intro i r μ' hi inv
    have hread : μ' (s + i) = L[i] := by rw [inv.2 _ (by omega), hseg i hi]
    have hprod : |sg * L[i]| ≤ (V : ℤ) := by rcases hsg with rfl | rfl <;> simpa using hL.getElem hi
    have habs := abs_mul sg L[i]
    refine Ends.callToThen (hEmod (d + 1) fr V Mo (sg * L[i]) μ' hM hprod hokE) ?_
      (by simp [Limits.Addr, abs_le, hread]; omega)
    rintro _ μ'' ⟨rfl, hkept⟩
    light_store (key + i) ((sg * L[i]) % (Mo : ℤ))
    refine ⟨_, _, rfl, fun j hj hji => ?_, (inv.2.then hkept fun b hb => ⟨hb, hb.1⟩).write (by omega) _⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hji | rfl
    · rw [Function.update_of_ne (by omega), hkept _ (by omega), inv.1 j hj hji]
    · exact Function.update_self ..
  · rintro r μ' ⟨written, kept⟩
    exact ⟨fun j hj => (written j (by simpa using hj) (by simpa using hj)).trans (by simp), kept⟩

def tallyBody : Stmt :=
  .for 4 (v 0) (.store (v 2 +' M (v 1 +' v 4)) (M (v 2 +' M (v 1 +' v 4)) +' v 3))

theorem tally_spec {p : ℕ} (hP : P[p]? = some tallyBody) : TallySpec lim P p := by
  intro d key cnt cap δ K μ hK hδ hseg hap hbd hkey hcnt hw hword
  refine ⟨_, hP, Ends.forFrame (fun i μ' =>
    (∀ r < cap, μ' (cnt + r) = μ (cnt + r) + δ * ((K.take i).count r : ℤ)) ∧ SameOutside μ μ' cnt cap)
    K.length ⟨fun _ _ => by simp, .refl⟩ ?_ ?_ (hT := by simp [tTally]; omega)⟩
  · intro i μ' hi inv
    have hk : K[i] < cap := hK _ (List.getElem_mem hi)
    have hread : μ' (key + i) = (K[i] : ℕ) := by rw [inv.2 _ (by omega), SegN.getElem hseg hi]
    have hcount : (K.take i).count K[i] ≤ i := List.count_le_length.trans (by simp)
    have hcell := inv.1 _ hk; have hold := abs_le.1 (hbd _ hk)
    refine Ends.storeTo (cnt + K[i]) (μ' (cnt + K[i]) + δ) ⟨rfl, fun r hr => ?_, inv.2.write (by omega) _⟩ ?_
    · dsimp only; rw [List.count_take_succ K r hi]
      by_cases hrk : K[i] = r
      · subst hrk; rw [Function.update_self, hcell, if_pos rfl]; push_cast; ring
      · rw [Function.update_of_ne (by omega), inv.1 r hr, if_neg hrk, Nat.add_zero]
    · rcases hδ with rfl | rfl <;> simp [Limits.Addr, abs_le, hread] <;> omega
  · exact fun μ' inv => ⟨fun r hr => (inv.1 r hr).trans (by rw [List.take_length]), inv.2⟩

structure BucketPre (lim : Limits) (μ : ℕ → ℤ) (d fr V Mo s cnt cap : ℕ) (L : List ℤ) : Prop where
  modulus_pos : 1 ≤ Mo
  modulus_le : Mo ≤ cap
  bounded : AbsLe L V
  list : Seg μ s L
  zero : ZeroAt μ cnt cap
  belowList : s + L.length ≤ fr
  belowTable : cnt + cap ≤ fr
  apart : Apart s L.length cnt cap
  ok : (collNeed L.length V Mo).Ok lim fr d

structure Counted (μ : ℕ → ℤ) (fr cnt cap : ℕ) (K : List ℕ) : Prop where
  keys : SegN μ fr K
  counts : ∀ q < cap, μ (cnt + q) = (K.count q : ℤ)

theorem sq_add_le_word {n V Mo : ℕ} (h : ((wordNeed n V Mo : ℕ) : ℤ) ≤ lim.word) :
    (n : ℤ) * n + 4 * n + 17 ≤ lim.word := by
  have hMV : 1 ≤ (Mo + 1) * (V + 1) := Nat.mul_pos (by omega) (by omega)
  have hle : n * n + 4 * n + 17 ≤ wordNeed n V Mo :=
    calc n * n + 4 * n + 17 ≤ 64 * (n + 1) ^ 2 * 1 := by nlinarith
      _ ≤ 64 * (n + 1) ^ 2 * ((Mo + 1) * (V + 1)) := Nat.mul_le_mul_left _ hMV
      _ = wordNeed n V Mo := by unfold wordNeed; ring
  exact le_trans (by exact_mod_cast hle) h

theorem sameOn_of_zeroAt {R : ℕ → Prop} {μ μ' : ℕ → ℤ} {cnt cap : ℕ}
    (h : SameOn (fun b => R b ∧ Outside cnt cap b) μ μ') (hz : ZeroAt μ cnt cap)
    (hz' : ZeroAt μ' cnt cap) : SameOn R μ μ' := fun b hb => by
  by_cases hin : Outside cnt cap b
  · exact h b ⟨hb, hin⟩
  · obtain ⟨q, rfl⟩ : ∃ q, b = cnt + q := ⟨b - cnt, by omega⟩
    rw [hz q (by omega), hz' q (by omega)]

theorem Counted.of_sameOutside {μ μ' : ℕ → ℤ} {fr cnt cap a n : ℕ} {K : List ℕ}
    (h : Counted μ fr cnt cap K) (hs : SameOutside μ μ' a n) (hfr : a + n ≤ fr)
    (hap : Apart a n cnt cap) : Counted μ' fr cnt cap K :=
  ⟨h.keys.of_sameOutside hs (Or.inr hfr), fun q hq => (hs _ (by omega)).trans (h.counts q hq)⟩

namespace BucketPre

variable {μ μ₁ : ℕ → ℤ} {d fr V Mo s cnt cap pResid pTally : ℕ} {L : List ℤ} {K : List ℕ}

theorem resid_meets (C : BucketPre lim μ d fr V Mo s cnt cap L) (hResid : ResidSpec lim P pResid)
    {sg : ℤ} (hsg : sg = 1 ∨ sg = -1) :
    Meets lim P pResid (d + 1) [L.length, s, sg, Mo, fr, (fr + L.length : ℕ)] μ (tResid L.length V)
      fun _ μ₁ => SegN μ₁ fr (keys Mo (L.map (sg * ·))) ∧ Kept μ μ₁ fr := by
  have hlist := C.belowList
  refine (hResid (d + 1) (fr + L.length) V Mo s fr sg L μ C.modulus_pos hsg C.bounded C.list
    (by omega) le_rfl (Or.inl hlist) (C.ok.mono le_rfl (by simp only [residNeed, collNeed]; omega)
      (by simp only [residNeed, collNeed]; omega))).mono le_rfl ?_
  rintro _ μ₁ ⟨written, kept⟩
  exact ⟨by rwa [SegN, map_cast_keys C.modulus_pos, List.map_map], kept.mono fun b hb => ⟨by omega, Or.inl hb⟩⟩

private theorem tally_meets (C : BucketPre lim μ d fr V Mo s cnt cap L) (hTally : TallySpec lim P pTally)
    (hlen : K.length = L.length) (hlt : ∀ q ∈ K, q < Mo) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (hkeys : SegN μ₁ fr K) (hbd : ∀ q < cap, |μ₁ (cnt + q)| ≤ (L.length : ℤ)) :
    Meets lim P pTally (d + 1) [L.length, fr, cnt, δ] μ₁ (tTally L.length) fun _ μ₂ =>
      (∀ q < cap, μ₂ (cnt + q) = μ₁ (cnt + q) + δ * (K.count q : ℤ)) ∧ SameOutside μ₁ μ₂ cnt cap := by
  have hcells := C.ok.cells; have htable := C.belowTable; have hword := sq_add_le_word C.ok.word
  have hsq : (0 : ℤ) ≤ (L.length : ℤ) * L.length := by positivity
  simp only [collNeed] at hcells
  have h := hTally (d + 1) fr cnt cap δ K μ₁ (fun q hq => (hlt q hq).trans_le C.modulus_le) hδ hkeys (Or.inr htable)
  rw [hlen] at h; exact h hbd (by omega) (by omega) C.ok.space (by omega)

theorem count_meets (C : BucketPre lim μ d fr V Mo s cnt cap L) (hTally : TallySpec lim P pTally)
    (hlen : K.length = L.length) (hlt : ∀ q ∈ K, q < Mo) (hkeys : SegN μ₁ fr K)
    (kept : Kept μ μ₁ fr) :
    Meets lim P pTally (d + 1) [L.length, fr, cnt, 1] μ₁ (tTally L.length) fun _ μ₂ =>
      Counted μ₂ fr cnt cap K ∧ KeptBut μ μ₂ fr cnt cap := by
  have htable := C.belowTable
  have hzero : ZeroAt μ₁ cnt cap := fun q hq => (kept _ (by omega)).trans (C.zero q hq)
  refine (C.tally_meets hTally hlen hlt (Or.inl rfl) hkeys fun q hq => by simp [hzero q hq]).mono le_rfl ?_
  rintro _ μ₂ ⟨counts, same⟩
  exact ⟨⟨hkeys.of_sameOutside same (Or.inr htable), fun q hq => by rw [counts q hq, hzero q hq]; ring⟩,
    kept.then same fun _ hb => hb⟩

theorem uncount_meets (C : BucketPre lim μ d fr V Mo s cnt cap L) (hTally : TallySpec lim P pTally)
    (hlen : K.length = L.length) (hlt : ∀ q ∈ K, q < Mo) (h : Counted μ₁ fr cnt cap K) :
    Meets lim P pTally (d + 1) [L.length, fr, cnt, -1] μ₁ (tTally L.length) fun _ μ₂ =>
      ZeroAt μ₂ cnt cap ∧ SameOutside μ₁ μ₂ cnt cap := by
  refine (C.tally_meets hTally hlen hlt (Or.inr rfl) h.keys fun q hq => ?_).mono le_rfl ?_
  · rw [h.counts q hq, abs_of_nonneg (by positivity), ← hlen]; exact_mod_cast List.count_le_length
  · rintro _ μ₂ ⟨counts, same⟩; exact ⟨fun q hq => by rw [counts q hq, h.counts q hq]; ring, same⟩

end BucketPre

def collBody (pResid pTally : ℕ) : Stmt :=
  .call pResid [v 0, v 1, k 1, v 2, v 4, v 4 +' v 0] 5 ;;
  .call pTally [v 0, v 4, v 3, k 1] 5 ;;
  .set 7 (k 0) ;;
  .for 6 (v 0) (.set 7 (v 7 +' M (v 3 +' M (v 4 +' v 6)) -' k 1)) ;;
  .call pTally [v 0, v 4, v 3, k 0 -' k 1] 5 ;;
  .set 0 (v 7)

theorem coll_spec {p pResid pTally : ℕ} (hP : P[p]? = some (collBody pResid pTally))
    (hResid : ResidSpec lim P pResid) (hTally : TallySpec lim P pTally) : CollSpec lim P p := by
  intro d fr V Mo s len cnt cap S μ hmem hok
  obtain ⟨L, rfl, hseg, hnd, rfl⟩ := hmem.set
  have C : BucketPre lim μ d fr V Mo s cnt cap L :=
    ⟨hmem.modulus_pos, hmem.modulus_le, fun x hx => hmem.bdd x (List.mem_toFinset.2 hx),
      hseg, hmem.zero, hmem.belowSet, hmem.belowTable, hmem.apart, hok⟩
  refine ⟨_, hP, ?_⟩
  have hM := C.modulus_pos; have hw := hok.space; have hword := sq_add_le_word hok.word
  have hcells := hok.cells; have hdepth := hok.depth; have htable := C.belowTable
  have hsq : (0 : ℤ) ≤ (L.length : ℤ) * L.length := by positivity
  simp only [collNeed] at hcells hdepth
  light_call (by simpa using C.resid_meets hResid (Or.inl rfl)) using tColl with _ μ₁ ⟨hkeys, kept₁⟩
  light_call (C.count_meets hTally (length_keys Mo L) (keys_lt hM L) hkeys kept₁) using tColl with r μ₂ ⟨counted, kept₂⟩
  let part := fun i => (((keys Mo L).take i).map fun q => ((keys Mo L).count q : ℤ) - 1).sum
  have hsucc : ∀ {i} (hi : i < (keys Mo L).length), part (i + 1) = part i + (((keys Mo L).count (keys Mo L)[i] : ℤ) - 1) :=
    fun hi => by simp [part, List.take_add_one, List.getElem?_eq_getElem hi]
  have hbd : ∀ i ≤ (keys Mo L).length, 0 ≤ part i ∧ part i ≤ (i : ℤ) * ((keys Mo L).length : ℤ) := by
    intro i; induction i with
    | zero => intro _; simp [part]
    | succ i ih =>
      intro hi; obtain ⟨hl, hh⟩ := ih (by omega)
      have h1 : 1 ≤ (keys Mo L).count (keys Mo L)[i] := List.count_pos_iff.2 (List.getElem_mem _)
      have h2 : (keys Mo L).count (keys Mo L)[i] ≤ (keys Mo L).length := List.count_le_length
      rw [hsucc (by omega)]; push_cast; exact ⟨by omega, by nlinarith⟩
  light_set 0 using tColl
  refine Ends.next (20 * L.length + 10)
    (Ends.for (fun i σ => σ = ⟨frame [L.length, s, Mo, cnt, fr, r, i, part i], μ₂⟩)
      L.length 12 (by simp [update_frame_setLocal, part]) ?_ ?_ (by rintro _ _ - - rfl; simp) (hT := by simp; omega))
    (by simp [tColl]; omega)
  · rintro i _ hi - rfl
    have hiK : i < (keys Mo L).length := by rwa [length_keys]
    have hq : (keys Mo L)[i] < cap := (keys_lt hM _ _ (List.getElem_mem hiK)).trans_le C.modulus_le
    have hkey : μ₂ (fr + i) = ((keys Mo L)[i] : ℕ) := counted.keys.getElem hiK
    have hcount := counted.counts _ hq
    have hone : 1 ≤ (keys Mo L).count (keys Mo L)[i] := List.count_pos_iff.2 (List.getElem_mem _)
    have hlen : (keys Mo L).count (keys Mo L)[i] ≤ L.length := length_keys Mo L ▸ List.count_le_length
    obtain ⟨hlow, hhigh⟩ := hbd i hiK.le
    have hhigh' : part i ≤ (L.length : ℤ) * L.length :=
      hhigh.trans (length_keys Mo L ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hiK.le) (by positivity))
    refine Ends.setTo (part (i + 1)) ⟨by simp, by rw [update_frame_setLocal]; rfl⟩ ?_
    rw [hsucc hiK]; simp [Limits.Addr, abs_le, hkey, hcount]; omega
  rintro _ - rfl
  light_call (C.uncount_meets hTally (length_keys Mo L) (keys_lt hM L) counted) using tColl with _ μ₃ ⟨zero₃, same₃⟩
  refine Ends.setTo (coll L.toFinset Mo : ℤ)
    ⟨by simp, sameOn_of_zeroAt (kept₂.then same₃ fun _ hb => ⟨hb, hb.2⟩) C.zero zero₃⟩ ?_ (by simp [tColl]; omega)
  have hcoll : (coll L.toFinset Mo : ℤ) = part L.length := by
    rw [coll_eq_sum, List.sum_toFinset _ hnd, Nat.cast_list_sum, List.map_map]
    simp only [part, ← length_keys Mo L, List.take_length, keys, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    dsimp only [Function.comp_apply]
    rw [← Int.natCast_toNat_emod hM x, card_bucket hM hnd]
    have : 1 ≤ (keys Mo L).count (x % (Mo : ℤ)).toNat := List.count_pos_iff.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [Int.natCast_toNat_emod hM x]
    change ((List.count (x % (Mo : ℤ)).toNat (keys Mo L) - 1 : ℕ) : ℤ) =
      (List.count (x % (Mo : ℤ)).toNat (keys Mo L) : ℤ) - 1
    omega
  simp [hcoll]

def heavyBody (pResid pTally : ℕ) : Stmt :=
  .call pResid [v 0, v 1, k 1, v 2, v 5, v 5 +' v 0] 6 ;;
  .call pTally [v 0, v 5, v 4, k 1] 6 ;;
  .set 8 (k 0) ;;
  .for 7 (v 0) (.ite (k 1 <' M (v 4 +' M (v 5 +' v 7)))
    (.store (v 3 +' v 8) (M (v 1 +' v 7)) ;; .set 8 (v 8 +' k 1)) .skip) ;;
  .call pTally [v 0, v 5, v 4, k 0 -' k 1] 6 ;;
  .set 0 (v 8)

theorem heavy_spec {p pResid pTally : ℕ} (hP : P[p]? = some (heavyBody pResid pTally))
    (hResid : ResidSpec lim P pResid) (hTally : TallySpec lim P pTally) : HeavySpec lim P p := by
  intro d fr V Mo s len out cnt cap S μ hmem O hok
  obtain ⟨L, rfl, hseg, hnd, rfl⟩ := hmem.set
  have C : BucketPre lim μ d fr V Mo s cnt cap L :=
    ⟨hmem.modulus_pos, hmem.modulus_le, fun x hx => hmem.bdd x (List.mem_toFinset.2 hx),
      hseg, hmem.zero, hmem.belowSet, hmem.belowTable, hmem.apart, hok⟩
  refine ⟨_, hP, ?_⟩
  have hout := O.below; have hapc := O.apartTable; have hM := C.modulus_pos
  light_facts C O hok
  have hword := sq_add_le_word hok.word; have hcells := hok.cells; have hdepth := hok.depth
  have hsq : (0 : ℤ) ≤ (L.length : ℤ) * L.length := by positivity
  simp only [collNeed] at hcells hdepth
  light_call (by simpa using C.resid_meets hResid (Or.inl rfl)) using tHeavy with _ μ₁ ⟨hkeys, kept₁⟩
  light_call (C.count_meets hTally (length_keys Mo L) (keys_lt hM L) hkeys kept₁) using tHeavy with r μ₂ ⟨counted, kept₂⟩
  have hseg₂ : Seg μ₂ s L := C.list.keep
  let pred := fun x : ℤ => decide (2 ≤ (keys Mo L).count (x % (Mo : ℤ)).toNat)
  let hp := fun i => Spec.passList pred id L i
  light_set 0 using tHeavy
  refine Ends.next (30 * L.length + 10)
    (Ends.for (fun i σ => ∃ μ',
      σ = ⟨frame [L.length, s, Mo, out, cnt, fr, r, i, (hp i).length], μ'⟩ ∧
        Seg μ' out (hp i) ∧ SameOutside μ₂ μ' out L.length) L.length 22
      ⟨μ₂, by simp [update_frame_setLocal, hp], by simp [hp], .refl⟩ ?_ ?_
      (by rintro _ _ - - ⟨_, rfl, -⟩; simp) (hT := by simp; omega)) (by simp [tHeavy]; omega)
  · rintro i _ hi - ⟨μ', rfl, written, same⟩
    have hiK : i < (keys Mo L).length := by rwa [length_keys]
    have hq : (keys Mo L)[i] < Mo := keys_lt hM _ _ (List.getElem_mem hiK)
    have hqi : (keys Mo L)[i] = (L[i] % (Mo : ℤ)).toNat := by simp [keys]
    have hkey : μ' (fr + i) = ((keys Mo L)[i] : ℕ) := (same _ (Or.inr (by omega))).trans (counted.keys.getElem hiK)
    have hcount : μ' (cnt + (keys Mo L)[i]) = ((keys Mo L).count (keys Mo L)[i] : ℤ) :=
      (same _ (by omega)).trans (counted.counts _ (by omega))
    have hread : μ' (s + i) = L[i] := (same _ (by omega)).trans (hseg₂ i hi)
    have hj : (hp i).length ≤ i := Spec.length_passList_le _ _ _ _
    refine Ends.iteLast (fun hheavy => ?_) (fun hlight => ?_) (by light_side [hkey])
    · have htwo : 2 ≤ (keys Mo L).count (keys Mo L)[i] := by
        have : 1 < (keys Mo L).count (keys Mo L)[i] := by simpa [hkey, hcount] using hheavy
        omega
      have hsucc : hp (i + 1) = hp i ++ [L[i]] := Spec.passList_succ_of id hi (by simpa [pred, ← hqi] using htwo)
      light_store (out + (hp i).length) L[i] using hread
      light_set ((hp (i + 1)).length : ℤ) using hsucc
      exact ⟨by simp, _, by rw [update_frame_setLocal]; rfl, hsucc ▸ written.snoc _, same.update ⟨by omega, by omega⟩ _⟩
    · have hnot : ¬ 2 ≤ (keys Mo L).count (keys Mo L)[i] := fun htwo => hlight (by simpa [hkey, hcount] using Nat.lt_of_succ_le htwo)
      have hsucc : hp (i + 1) = hp i := Spec.passList_succ_of_not id hi (by simpa [pred, ← hqi] using hnot)
      exact Ends.skip ⟨by simp, μ', by rw [update_frame_setLocal, hsucc]; rfl, hsucc ▸ written, same⟩
  rintro _ - ⟨μ₃, rfl, written, same₃⟩
  have hplen : hp L.length = L.filter pred := by rw [show hp L.length = _ from Spec.passList_length _ _ _, List.map_id]
  rw [hplen] at written
  light_call (C.uncount_meets hTally (length_keys Mo L) (keys_lt hM L)
    (counted.of_sameOutside same₃ hout hapc)) using tHeavy with _ μ₄ ⟨zero₄, same₄⟩
  have hfin : (L.filter pred).toFinset = heavy L.toFinset Mo := by
    ext x; simp only [pred, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    have hiff : ∀ hx : x ∈ L, x ∈ heavy L.toFinset Mo ↔ 2 ≤ #(bucket L.toFinset Mo (x % (Mo : ℤ))) := fun hx => by
      have hxb : x ∈ bucket L.toFinset Mo (x % (Mo : ℤ)) := by simp [bucket, hx]
      constructor
      · intro h; obtain ⟨-, y, hy, hne, hdvd⟩ := Finset.mem_filter.1 h
        exact Finset.one_lt_card.2 ⟨y, Finset.mem_filter.2 ⟨hy, ((natCast_dvd_sub_iff_emod_eq Mo x y).1 hdvd).symm⟩, x, hxb, hne⟩
      · intro h; obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne h x; obtain ⟨hyS, hyr⟩ := Finset.mem_filter.1 hy
        exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hx, y, hyS, hne, (natCast_dvd_sub_iff_emod_eq Mo x y).2 hyr.symm⟩
    constructor
    · rintro ⟨hx, h⟩; rw [hiff hx, ← Int.natCast_toNat_emod hM x, card_bucket hM hnd]; exact h
    · intro h; have hx : x ∈ L := List.mem_toFinset.1 (heavy_subset _ _ h)
      rw [hiff hx, ← Int.natCast_toNat_emod hM x, card_bucket hM hnd] at h; exact ⟨hx, h⟩
  have hnd' : (L.filter pred).Nodup := hnd.filter _
  have hcard : #(heavy L.toFinset Mo) = (L.filter pred).length := by rw [← hfin, List.toFinset_card_of_nodup hnd']
  have hle : (L.filter pred).length ≤ L.length := List.length_filter_le _ _
  refine Ends.setTo (#(heavy L.toFinset Mo) : ℤ) ⟨by simp, ⟨L.filter pred, hcard.symm, written.keep, hnd', hfin⟩,
    sameOn_of_zeroAt ((kept₂.then same₃ fun _ hb => ⟨⟨hb.1.1, hb.2⟩, hb.1.2⟩).then same₄ fun _ hb => ⟨hb, hb.2⟩) C.zero zero₄⟩
    (by simp [hcard, hplen]) (by simp [tHeavy]; omega)

end Light.Sec3.ChanHe
