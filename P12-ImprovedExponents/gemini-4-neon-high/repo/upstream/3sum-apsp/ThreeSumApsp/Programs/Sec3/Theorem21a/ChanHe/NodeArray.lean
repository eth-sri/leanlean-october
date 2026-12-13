module

public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Buckets
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.NodeMemory

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec.ChanHeArray

private def padVal (V t : ℕ) : ℤ :=
  if t = 0 then 10 * (6 * V + 4) else if t = 1 then (2 * V + 1) + (6 * V + 4)
  else if t = 2 then (2 * V + 1) + 3 * (6 * V + 4) else -(2 * V + 1) + 4 * (6 * V + 4)

def placeStmt (pResid pTally : ℕ) : Stmt :=
  .set 26 (v 11 +' v 23) ;;
  .call pResid [v 23, v 22, v 20, v 0, v 11, v 26] 18 ;;
  .call pTally [v 23, v 11, v 10, k 1] 18 ;;
  .for 14 (v 23) (
    .set 16 (M (v 11 +' v 14)) ;;
    .ite (M (v 10 +' v 16) =' k 1)
      (.set 15 (v 9 +' k 4 *' v 16 +' v 24) ;;
       .set 17 (v 20 *' M (v 22 +' v 14) +' v 21) ;;
       .store (v 15) (v 17) ;;
       .store (v 15 +' v 25) (v 17))
      .skip) ;;
  .call pTally [v 23, v 11, v 10, k 0 -' k 1] 18

def nodeArrayBody (pResid pTally : ℕ) : Stmt :=
  .set 12 (k 2 *' v 7 +' k 1) ;; .set 13 (k 3 *' v 12 +' k 1) ;;
  .set 19 (k 2 *' (v 8 *' v 8)) ;; .set 27 (k 10 *' v 13) ;;
  .set 28 (v 12 +' v 13) ;; .set 29 (v 12 +' k 3 *' v 13) ;; .set 30 (k 4 *' v 13 -' v 12) ;;
  .for 14 (v 19) (
    .store (v 9 +' k 4 *' v 14) (v 27) ;; .store (v 9 +' k 4 *' v 14 +' k 1) (v 28) ;;
    .store (v 9 +' k 4 *' v 14 +' k 2) (v 29) ;; .store (v 9 +' k 4 *' v 14 +' k 3) (v 30)) ;;
  .set 20 (k 1) ;; .set 21 (v 13) ;; .set 22 (v 1) ;; .set 23 (v 2) ;; .set 24 (k 1) ;; .set 25 (k 0) ;;
  placeStmt pResid pTally ;;
  .set 21 (k 3 *' v 13) ;; .set 22 (v 3) ;; .set 23 (v 4) ;; .set 24 (k 2) ;;
  placeStmt pResid pTally ;;
  .set 20 (k 0 -' k 1) ;; .set 21 (k 4 *' v 13) ;; .set 22 (v 5) ;; .set 23 (v 6) ;; .set 24 (k 3) ;; .set 25 (k 4 *' v 0) ;;
  placeStmt pResid pTally

private abbrev arrLoc (Mo s₁ l₁ s₂ l₂ s₃ l₃ V m y cnt fr : ℕ) (idx ad key val res fr2 sg g : ℤ)
    (s len off δ : ℕ) : List ℤ :=
  [Mo, s₁, l₁, s₂, l₂, s₃, l₃, V, m, y, cnt, fr, 2 * V + 1, 6 * V + 4, idx, ad, key, val, res,
    (2 * (m * m) : ℕ), sg, g, s, len, off, δ, fr2, padVal V 0, padVal V 1, padVal V 2, padVal V 3]

private theorem place_arr {lim : Limits} {P : Program} {d pResid pTally Mo s₁ l₁ s₂ l₂ s₃ l₃ V m y cnt fr s off δ cap ylen : ℕ}
    {μ : ℕ → ℤ} {sg g pd : ℤ} {L : List ℤ}
    (hR : ResidSpec lim P pResid) (hT : TallySpec lim P pTally)
    (C : BucketPre lim μ d fr V Mo s cnt cap L) (hsg : sg = 1 ∨ sg = -1)
    (hby : y + ylen ≤ fr) (has : Apart y ylen s L.length) (hat : Apart y ylen cnt cap)
    (hroom : 4 * Mo + δ ≤ ylen) (hoff : off < 4) (hδ : δ = 0 ∨ 4 * Mo ≤ δ)
    (hval : |g| + V ≤ lim.word) (hnd : L.Nodup)
    (hpad : ∀ r < Mo, ∀ e, (e = 0 ∨ e = δ) → μ (y + 4 * r + off + e) = pd + g)
    (idx ad key val res fr2 : ℤ) :
    Ends lim P d (placeStmt pResid pTally)
      ⟨frame (arrLoc Mo s₁ l₁ s₂ l₂ s₃ l₃ V m y cnt fr idx ad key val res fr2 sg g s L.length off δ), μ⟩
      (tResid L.length V + 2 * tTally L.length + 45 * L.length + 32) fun σ' =>
      ∃ (idx' ad' key' val' res' fr2' : ℤ) (μ' : ℕ → ℤ),
        σ' = ⟨frame (arrLoc Mo s₁ l₁ s₂ l₂ s₃ l₃ V m y cnt fr idx' ad' key' val' res' fr2' sg g s L.length off δ), μ'⟩ ∧
        (∀ r < Mo, ∀ e, (e = 0 ∨ e = δ) → μ' (y + 4 * r + off + e) = arr (L.map (sg * ·)).toFinset Mo pd r + g) ∧
        SameOn (fun b => b < fr ∧ ¬ ∃ r < Mo, b = y + 4 * r + off ∨ b = y + 4 * r + off + δ) μ μ' := by
  let K := keys Mo (L.map (sg * ·))
  let cell : ℕ → Prop := fun b => ∃ r < Mo, b = y + 4 * r + off ∨ b = y + 4 * r + off + δ
  have hcell_lt : ∀ b, cell b → y ≤ b ∧ b < y + ylen := fun b ⟨r, hr, hb⟩ => by omega
  have hlen : K.length = L.length := by simp [K]
  have hlt := keys_lt C.modulus_pos (L.map (sg * ·))
  have hword := sq_add_le_word C.ok.word
  have hsq : (0 : ℤ) ≤ (L.length : ℤ) * L.length := by positivity
  have hnd' : (L.map (sg * ·)).Nodup := hnd.map fun u w huw => by rcases hsg with rfl | rfl <;> simpa using huw
  light_facts C C.ok
  have hcells := C.ok.cells; have hdepth := C.ok.depth; simp only [collNeed] at hcells hdepth
  unfold placeStmt
  light_set (fr + L.length : ℕ)
  light_call (C.resid_meets hR hsg) with - μ₁ ⟨hkeys, kept₁⟩
  light_call (C.count_meets hT hlen hlt hkeys kept₁) with res₁ μ₂ ⟨counted, kept₂⟩
  have hL₂ : Seg μ₂ s L := C.list.of_sameOn kept₂ fun i hi => by omega
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    (∀ r < Mo, ∀ e, (e = 0 ∨ e = δ) → μ' (y + 4 * r + off + e) =
      if K.count r = 1 ∧ r ∈ K.take j then arr (L.map (sg * ·)).toFinset Mo pd r + g
      else μ₂ (y + 4 * r + off + e)) ∧ SameOn (fun b => ¬ cell b) μ₂ μ'
  refine Ends.next (45 * L.length + 6) (Ends.forShape
    (fun j (x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) μ' =>
      ⟨frame (arrLoc Mo s₁ l₁ s₂ l₂ s₃ l₃ V m y cnt fr j x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 sg g s L.length off δ), μ'⟩)
    Inv L.length 37 (idx, ad, key, val, res₁, (fr + L.length : ℕ))
    ⟨fun _ _ _ _ => by simp, .refl⟩ ?_ ?_) (by light_time)
  · intro j x μ' hj inv
    have hjK : j < K.length := hlen ▸ hj
    have hkey_lt := hlt _ (List.getElem_mem hjK)
    have hout : ∀ b, (b < y ∨ y + ylen ≤ b) → μ' b = μ₂ b := fun b hb =>
      inv.2 b fun hc => by have := hcell_lt b hc; omega
    have hkey : μ' (fr + j) = (K[j] : ℕ) := (hout _ (by omega)).trans (counted.keys.getElem hjK)
    have hcount : μ' (cnt + K[j]) = (K.count K[j] : ℤ) := (hout _ (by omega)).trans (counted.counts _ (by omega))
    have hread : μ' (s + j) = L[j] := (hout _ (by omega)).trans (hL₂ j hj)
    have hV : |sg * L[j]| ≤ (V : ℤ) := by rcases hsg with rfl | rfl <;> simpa using C.bounded.getElem hj
    have hprod := abs_le.1 hV; have habs := abs_mul sg L[j]; have hg' := abs_le.1 (le_refl |g|)
    have htake : ∀ r, r ∈ K.take (j + 1) ↔ r ∈ K.take j ∨ r = K[j] := fun r => by
      rw [List.take_succ_eq_append_getElem hjK, List.mem_append, List.mem_singleton]
    light_set K[j] using hkey
    light_if hone hmany : K.count K[j] = 1 using hcount
    · light_set (y + 4 * K[j] + off : ℕ)
      light_set (sg * L[j] + g) using hread
      light_store (y + 4 * K[j] + off) (sg * L[j] + g)
      light_store (y + 4 * K[j] + off + δ) (sg * L[j] + g)
      have hv : sg * L[j] + g = arr (L.map (sg * ·)).toFinset Mo pd K[j] + g := by
        have h := arr_of_count_eq_one C.modulus_pos hnd' pd (j := j) (by simpa using hj)
        simp only [List.getElem_map] at h
        have hK : K[j] = (sg * L[j] % (Mo : ℤ)).toNat := by simp [K, keys]
        rw [hK, h (by simpa [K, keys, hK] using hone)]
      refine ⟨(j, (y + 4 * K[j] + off : ℕ), K[j], sg * L[j] + g, x.2.2.2.2.1, x.2.2.2.2.2), _, rfl,
        fun r hr e he => ?_, fun b hb => ?_⟩
      · by_cases hrK : r = K[j]
        · subst hrK; rw [if_pos ⟨hone, (htake _).2 (Or.inr rfl)⟩, ← hv]
          rcases he with rfl | rfl <;> simp [Function.update_apply]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), inv.1 r hr e he]
          simp only [htake, hrK, or_false]
      · rw [Function.update_of_ne fun hEq => hb ⟨_, hkey_lt, Or.inr hEq⟩,
          Function.update_of_ne fun hEq => hb ⟨_, hkey_lt, Or.inl hEq⟩, inv.2 b hb]
    · light_skip
      refine ⟨(j, x.2.1, K[j], x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2), μ', rfl, fun r hr e he => ?_, inv.2⟩
      rw [inv.1 r hr e he]
      by_cases hrK : r = K[j]
      · subst hrK; simp [hmany]
      · simp only [htake, hrK, or_false]
  · intro x₃ μ₃ inv
    have same₃ : SameOutside μ₂ μ₃ y ylen := SameOn.mono inv.2 fun b hb hc => by have := hcell_lt b hc; omega
    light_call (C.uncount_meets hT hlen hlt (counted.of_sameOutside same₃ hby hat)) with res' μ₄ ⟨zero₄, same₄⟩
    refine ⟨L.length, x₃.2.1, x₃.2.2.1, x₃.2.2.2.1, res', x₃.2.2.2.2.2, μ₄, rfl, fun r hr e he => ?_, ?_⟩
    · have := hcell_lt (y + 4 * r + off + e) ⟨r, hr, by omega⟩
      rw [same₄ _ (by omega), inv.1 r hr e he, ← hlen, List.take_length, kept₂ _ (by omega)]
      by_cases hone : K.count r = 1
      · rw [if_pos ⟨hone, List.count_pos_iff.1 (by omega)⟩]
      · rw [if_neg fun h => hone h.1, arr_of_count_ne_one C.modulus_pos hnd' pd hone, hpad r hr e he]
    · exact sameOn_of_zeroAt ((kept₂.then inv.2 fun b hb => ⟨⟨hb.1.1, hb.2⟩, hb.1.2⟩).then same₄
        fun b hb => ⟨hb, hb.2⟩) C.zero zero₄

theorem nodeArray_spec {lim : Limits} {P : Program} {p pResid pTally : ℕ}
    (hp : P[p]? = some (nodeArrayBody pResid pTally))
    (hR : ResidSpec lim P pResid) (hT : TallySpec lim P pTally) : NodeArraySpec lim P p := by
  rintro ⟨⟨fr, n, V, m, np, pr, cnt⟩, ⟨s₁, l₁, S₁⟩, ⟨s₂, l₂, S₂⟩, ⟨s₃, l₃, S₃⟩⟩ Mo y μ
    ⟨henv, h₁, h₂, h₃⟩ hM hMm ⟨hy, ay₁, ay₂, ay₃, ayc⟩ d hok
  obtain ⟨L₁, rfl, seg₁, nd₁, rfl⟩ : SetAt μ s₁ l₁ S₁ := h₁.set
  obtain ⟨L₂, rfl, seg₂, nd₂, rfl⟩ : SetAt μ s₂ l₂ S₂ := h₂.set
  obtain ⟨L₃, rfl, seg₃, nd₃, rfl⟩ : SetAt μ s₃ l₃ S₃ := h₃.set
  have hsq : 8 * m ^ 2 = 4 * (2 * (m * m)) := by ring
  dsimp only at henv h₁ h₂ h₃ hy ay₁ ay₂ ay₃ ayc hM hMm hok ⊢
  rw [hsq] at hy ay₁ ay₂ ay₃ ayc ⊢
  refine .of_body hp ?_
  have hword : 64 * ((V : ℤ) + 1) ≤ lim.word := by
    simpa using mul_le_word (x := 1) (y := 1) (z := 64 * (V + 1)) hok.word (Nat.one_le_pow _ _ (by omega)) (by omega) le_rfl
  light_facts henv h₁ h₂ h₃ hok
  have hcells := hok.cells; simp only [nodeArrayNeed] at hcells
  have hsq2 : m ^ 2 = m * m := pow_two m
  have hnonneg : (0 : ℤ) ≤ (m : ℤ) * m := by positivity
  have habs : |6 * (V : ℤ) + 4| = 6 * V + 4 := abs_of_nonneg (by positivity)
  have hgroups : 8 * ((m : ℤ) * m) ≤ lim.space := by
    have : 8 * (m * m) = 4 * (2 * (m * m)) := by ring
    exact_mod_cast (show 8 * (m * m) ≤ lim.space by omega)
  have hbc : cnt + m * m ≤ fr := henv.belowCnt
  have hpass : ∀ {μ' : ℕ → ℤ} {s : ℕ} {L : List ℤ},
      KeptBut μ μ' fr y (4 * (2 * (m * m))) → Seg μ s L → (∀ x ∈ L, |x| ≤ (V : ℤ)) →
      L.length ≤ n → s + L.length ≤ fr → Apart s L.length cnt (m * m) → Apart y (4 * (2 * (m * m))) s L.length →
      BucketPre lim μ' d fr V Mo s cnt (m * m) L := fun hk hs hbd hl hbl hap hay =>
    ⟨hM, hMm, hbd, hs.of_sameOn hk fun _ _ => by rcases hay with _ | _ <;> omega,
      fun q hq => (hk (cnt + q) ⟨by omega, by rcases ayc with _ | _ <;> [exact Or.inr (by omega); exact Or.inl (by omega)]⟩).trans (henv.zero q hq),
      hbl, henv.belowCnt, hap, hok.mono (wordNeed_mono hl hMm) (by simp only [collNeed, nodeArrayNeed]; omega) le_rfl⟩
  have hbd₁ : AbsLe L₁ V := fun x hx => h₁.bdd x (List.mem_toFinset.2 hx)
  have hbd₂ : AbsLe L₂ V := fun x hx => h₂.bdd x (List.mem_toFinset.2 hx)
  have hbd₃ : AbsLe L₃ V := fun x hx => h₃.bdd x (List.mem_toFinset.2 hx)
  have hKbut : ∀ {μa μb μc : ℕ → ℤ} {t : ℕ}, t < 4 →
      KeptBut μa μb fr y (4 * (2 * (m * m))) →
      SameOn (fun b => b < fr ∧ ¬ ∃ r < Mo, b = y + 4 * r + t ∨ b = y + 4 * r + t + 0) μb μc →
      KeptBut μa μc fr y (4 * (2 * (m * m))) := fun ht hk hs =>
    hk.then hs fun b hb => ⟨hb, hb.1, fun ⟨r, hr, hEq⟩ => by have := hb.2; omega⟩
  unfold nodeArrayBody tNodeArray; rw [pow_two]
  light_set (2 * V + 1); light_set (6 * V + 4); light_set (2 * (m * m) : ℕ)
  light_set (padVal V 0) using padVal; light_set (padVal V 1) using padVal
  light_set (padVal V 2) using padVal; light_set (padVal V 3) using padVal
  change Ends _ _ _ _ ⟨frame (arrLoc Mo s₁ L₁.length s₂ L₂.length s₃ L₃.length V m y cnt fr 0 0 0 0 0 0 0 0 0 0 0 0), μ⟩ _ _
  refine Ends.next (42 * (2 * (m * m)) + 6) (Ends.forFrame
    (fun j μ' => (∀ i < j, ∀ t < 4, μ' (y + 4 * i + t) = padVal V t) ∧ SameOutside μ μ' y (4 * (2 * (m * m))))
    (2 * (m * m)) ⟨fun _ hi => absurd hi (by omega), .refl⟩ ?_ ?_) (by light_time)
  · intro j μ' hj inv
    light_store (y + 4 * j) (padVal V 0); light_store (y + 4 * j + 1) (padVal V 1)
    light_store (y + 4 * j + 2) (padVal V 2); light_store (y + 4 * j + 3) (padVal V 3)
    refine ⟨rfl, fun i hi t ht => ?_, (((inv.2.update ⟨by omega, by omega⟩ _).update ⟨by omega, by omega⟩ _).update
      ⟨by omega, by omega⟩ _).update ⟨by omega, by omega⟩ _⟩
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), inv.1 i hlt t ht]
    · interval_cases t <;> simp
  · rintro μ₀ ⟨hpad, same₀⟩
    have kept₀ : KeptBut μ μ₀ fr y (4 * (2 * (m * m))) := SameOn.mono same₀ fun _ hb => hb.2
    light_set 1; light_set (6 * V + 4); light_set s₁; light_set L₁.length; light_set (1 : ℕ); light_set (0 : ℕ)
    change Ends _ _ _ _ ⟨frame (arrLoc Mo s₁ L₁.length s₂ L₂.length s₃ L₃.length V m y cnt fr (2 * (m * m) : ℕ) 0 0 0 0 0 1 (6 * V + 4) s₁ L₁.length 1 0), μ₀⟩ _ _
    light_piece (place_arr (g := 6 * V + 4) (off := 1) (δ := 0) hR hT (hpass kept₀ seg₁ hbd₁ h₁.le h₁.below h₁.apart ay₁) (Or.inl rfl) hy ay₁ ayc
      (by omega) (by omega) (Or.inl rfl) (by rw [abs_of_nonneg (by positivity)]; omega) nd₁ (pd := 2 * V + 1)
      (fun r hr e he => by obtain rfl : e = 0 := (by omega); simpa [padVal] using hpad r (by omega) 1 (by omega))
      _ _ _ _ _ _) with _ ⟨idx₁, ad₁, key₁, val₁, res₁, fr2₁, μ₁, rfl, hcol₁, same₁⟩
    have kept₁ : KeptBut μ μ₁ fr y (4 * (2 * (m * m))) := hKbut (by omega) kept₀ same₁
    light_set (3 * (6 * V + 4)); light_set s₂; light_set L₂.length; light_set (2 : ℕ)
    change Ends _ _ _ _ ⟨frame (arrLoc Mo s₁ L₁.length s₂ L₂.length s₃ L₃.length V m y cnt fr idx₁ ad₁ key₁ val₁ res₁ fr2₁ 1 (3 * (6 * V + 4)) s₂ L₂.length 2 0), μ₁⟩ _ _
    light_piece (place_arr (g := 3 * (6 * V + 4)) (off := 2) (δ := 0) hR hT (hpass kept₁ seg₂ hbd₂ h₂.le h₂.below h₂.apart ay₂) (Or.inl rfl) hy ay₂ ayc
      (by omega) (by omega) (Or.inl rfl) (by rw [abs_of_nonneg (by positivity)]; omega) nd₂ (pd := 2 * V + 1)
      (fun r hr e he => by
        obtain rfl : e = 0 := (by omega)
        rw [same₁ _ ⟨by omega, fun ⟨_, _, hEq⟩ => by omega⟩]; simpa [padVal] using hpad r (by omega) 2 (by omega))
      _ _ _ _ _ _) with _ ⟨idx₂, ad₂, key₂, val₂, res₂, fr2₂, μ₂, rfl, hcol₂, same₂⟩
    have kept₂ : KeptBut μ μ₂ fr y (4 * (2 * (m * m))) := hKbut (by omega) kept₁ same₂
    light_set (-1); light_set (4 * (6 * V + 4)); light_set s₃; light_set L₃.length; light_set (3 : ℕ); light_set (4 * Mo : ℕ)
    change Ends _ _ _ _ ⟨frame (arrLoc Mo s₁ L₁.length s₂ L₂.length s₃ L₃.length V m y cnt fr idx₂ ad₂ key₂ val₂ res₂ fr2₂ (-1) (4 * (6 * V + 4)) s₃ L₃.length 3 (4 * Mo)), μ₂⟩ _ _
    light_piece (place_arr (g := 4 * (6 * V + 4)) (off := 3) (δ := 4 * Mo) hR hT (hpass kept₂ seg₃ hbd₃ h₃.le h₃.below h₃.apart ay₃) (Or.inr rfl) hy ay₃ ayc
      (by omega) (by omega) (Or.inr le_rfl) (by rw [abs_of_nonneg (by positivity)]; omega) nd₃ (pd := -(2 * V + 1))
      (fun r hr e he => by
        have hp' : ∀ i < 2 * (m * m), μ₂ (y + 4 * i + 3) = -(2 * V + 1) + 4 * (6 * V + 4) := fun i hi => by
          rw [same₂ _ ⟨by omega, fun ⟨_, _, hEq⟩ => by omega⟩, same₁ _ ⟨by omega, fun ⟨_, _, hEq⟩ => by omega⟩]
          simpa [padVal] using hpad i hi 3 (by omega)
        rcases he with rfl | rfl
        · exact hp' r (by omega)
        · rw [show y + 4 * r + 3 + 4 * Mo = y + 4 * (r + Mo) + 3 by ring]; exact hp' _ (by omega))
      _ _ _ _ _ _) with _ ⟨_, _, _, _, _, _, μ₃, rfl, hcol₃, same₃⟩
    have hkeep3 : ∀ b, b < fr → (∀ i < 2 * (m * m), b ≠ y + 4 * i + 3) → μ₃ b = μ₂ b := fun b hb hne =>
      same₃ b ⟨hb, by
        rintro ⟨r, hr, hEq | hEq⟩
        · exact hne r (by omega) hEq
        · exact hne (r + Mo) (by omega) (by omega)⟩
    have kept₃ : KeptBut μ μ₃ fr y (4 * (2 * (m * m))) :=
      kept₂.then same₃ fun b hb => ⟨hb, hb.1, by rintro ⟨r, hr, hEq | hEq⟩ <;> (have := hb.2; omega)⟩
    refine ⟨fun u hu => ?_, kept₃⟩
    dsimp only
    obtain ⟨i, t, ht, rfl⟩ : ∃ i t, t < 4 ∧ u = 4 * i + t :=
      ⟨u / 4, u % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod u 4).symm⟩
    obtain ⟨c₀, c₁, c₂, c₃⟩ := oneArray_cells ⟨L₁.toFinset, L₂.toFinset, L₃.toFinset, Mo⟩ V i
    dsimp only at c₀ c₁ c₂ c₃
    rw [← Nat.add_assoc]
    have him : (L₃.map (-1 * ·)).toFinset = L₃.toFinset.image fun u => -u := by ext u; simp
    interval_cases t
    · rw [hkeep3 _ (by omega) (fun _ _ => by omega), same₂ _ ⟨by omega, fun ⟨_, _, hEq⟩ => by omega⟩,
        same₁ _ ⟨by omega, fun ⟨_, _, hEq⟩ => by omega⟩, hpad i (by omega) 0 (by omega), Nat.add_zero, c₀]; simp [padVal]
    · rw [hkeep3 _ (by omega) (fun _ _ => by omega), same₂ _ ⟨by omega, fun ⟨_, _, hEq⟩ => by omega⟩, c₁]
      by_cases hiM : i < Mo
      · simpa using hcol₁ i hiM 0 (Or.inl rfl)
      · rw [same₁ _ ⟨by omega, fun ⟨r, hr, hEq⟩ => by omega⟩, arr_of_le hM _ _ (by omega),
          hpad i (by omega) 1 (by omega)]; simp [padVal]
    · rw [hkeep3 _ (by omega) (fun _ _ => by omega), c₂]
      by_cases hiM : i < Mo
      · simpa using hcol₂ i hiM 0 (Or.inl rfl)
      · rw [same₂ _ ⟨by omega, fun ⟨r, hr, hEq⟩ => by omega⟩, same₁ _ ⟨by omega, fun ⟨_, _, hEq⟩ => by omega⟩,
          arr_of_le hM _ _ (by omega), hpad i (by omega) 2 (by omega)]; simp [padVal]
    · rw [c₃]; unfold arrZ pad; rw [him] at hcol₃
      by_cases hiM : i < Mo
      · rw [if_pos (by omega), Nat.mod_eq_of_lt hiM]; simpa using hcol₃ i hiM 0 (Or.inl rfl)
      · by_cases hi2 : i < 2 * Mo
        · have h := hcol₃ (i - Mo) (by omega) (4 * Mo) (Or.inr rfl)
          rw [show y + 4 * (i - Mo) + 3 + 4 * Mo = y + 4 * i + 3 by omega] at h
          rw [if_pos hi2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; simpa using h
        · rw [if_neg hi2, same₃ _ ⟨by omega, fun ⟨r, hr, hEq⟩ => by omega⟩,
            same₂ _ ⟨by omega, fun ⟨_, _, hEq⟩ => by omega⟩, same₁ _ ⟨by omega, fun ⟨_, _, hEq⟩ => by omega⟩,
            hpad i (by omega) 3 (by omega)]; simp [padVal]

end Light.Sec3.ChanHe
