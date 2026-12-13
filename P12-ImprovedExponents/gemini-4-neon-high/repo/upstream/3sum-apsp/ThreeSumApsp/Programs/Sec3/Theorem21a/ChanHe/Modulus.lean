module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.NodeMemory

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

def checkStmt (pColl xl xs xb : ℕ) : Stmt :=
  .call pColl [v xl, v xs, v 16, v 12, v 13] 17 ;;
  .ite (v xb <' v 17 *' v 10) (.set 18 (k 0)) .skip

def searchBody (pColl : ℕ) : Stmt :=
  .set 15 (k 0) ;;
  .for 14 (v 10) (
    .set 16 (v 0 *' M (v 11 +' v 14)) ;;
    .set 18 (k 1) ;;
    checkStmt pColl 2 1 7 ;;
    checkStmt pColl 4 3 8 ;;
    checkStmt pColl 6 5 9 ;;
    .ite (v 18 =' k 1) (.ite (v 15 =' k 0) (.set 15 (M (v 11 +' v 14))) .skip) .skip) ;;
  .ite (v 15 =' k 0) (.set 0 (k 1)) (.set 0 (v 15))

def modulusBody (pSearch pColl : ℕ) : Stmt :=
  .ite (v 7 =' k 0) (.set 0 (k 1)) (
    .call pSearch [k 1, v 0, v 1, v 2, v 3, v 4, v 5,
      k 3 *' v 6 *' v 1 *' v 1, k 3 *' v 6 *' v 3 *' v 3, k 3 *' v 6 *' v 5 *' v 5,
      v 7, v 8, v 9, v 10] 11 ;;
    .call pColl [v 1, v 0, v 11, v 9, v 10] 13 ;;
    .call pColl [v 3, v 2, v 11, v 9, v 10] 14 ;;
    .call pColl [v 5, v 4, v 11, v 9, v 10] 15 ;;
    .call pSearch [v 11, v 0, v 1, v 2, v 3, v 4, v 5,
      k 3 *' v 6 *' v 13, k 3 *' v 6 *' v 14, k 3 *' v 6 *' v 15,
      v 7, v 8, v 9, v 10] 12 ;;
    .set 0 (v 11 *' v 12))

private theorem check_ends {lim : Limits} {P : Program} {pColl d fr V Mo s len cnt cap np b xl xs xb : ℕ}
    {S : Finset ℤ} {loc μ : ℕ → ℤ} (hColl : CollSpec lim P pColl)
    (hB : BucketMem μ fr V Mo s len cnt cap S) (hok : (collNeed len V Mo).Ok lim fr (d + 1))
    (hprod : (len : ℤ) ^ 2 * np ≤ lim.word) (hxb : xb ≠ 17 := by decide)
    (hloc : loc xl = len ∧ loc xs = s ∧ loc xb = b ∧ loc 16 = Mo ∧ loc 12 = cnt ∧ loc 13 = fr ∧
      loc 10 = np := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    Ends lim P d (checkStmt pColl xl xs xb) ⟨loc, μ⟩ (15 + tColl len V) fun σ' =>
      ∃ μ', Kept μ μ' fr ∧ σ' = ⟨updateLocals loc [(17, (coll S Mo : ℤ)),
        (18, if coll S Mo * np ≤ b then loc 18 else 0)], μ'⟩ := by
  obtain ⟨el, es, eb, emod, ecnt, efr, enp⟩ := hloc
  have hdepth := hok.depth
  have hcoll : (coll S Mo : ℤ) * np ≤ lim.word :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hB.set.card ▸ coll_le_sq S Mo) (by positivity)) hprod
  have hnonneg : (0 : ℤ) ≤ (coll S Mo : ℤ) * np := by positivity
  unfold checkStmt
  refine Ends.callThen (hColl (d + 1) fr V Mo s len cnt cap S μ hB hok) ?_ (by simp [el, es, emod, ecnt, efr])
  rintro _ μ' ⟨rfl, kept⟩
  refine Ends.iteLast (fun hlarge => ?_) (fun hsmall => ?_) (by simp [enp]; omega)
  · have hlarge' : ¬ coll S Mo * np ≤ b := fun h => by
      have : (b : ℤ) < (coll S Mo : ℤ) * np := by simpa [hxb, eb, enp] using hlarge
      have : ((coll S Mo * np : ℕ) : ℤ) ≤ b := by exact_mod_cast h
      push_cast at this; omega
    exact Ends.setLast ⟨μ', kept, by simp [if_neg hlarge']⟩ (by simp; omega)
  · have hsmall' : coll S Mo * np ≤ b := by
      exact_mod_cast not_lt.1 (show ¬ (b : ℤ) < (coll S Mo : ℤ) * np by simpa [hxb, eb, enp] using hsmall)
    refine Ends.skip ⟨μ', kept, ?_⟩
    rw [if_pos hsmall', updateLocals, updateLocals, updateLocals,
      show loc 18 = Function.update loc 17 (coll S Mo : ℤ) 18 by simp, Function.update_eq_self]

private def hit (good : ℕ → Prop) [DecidablePred good] (l : List ℕ) : ℕ :=
  (l.find? fun q => decide (good q)).getD 0

theorem modulusSpec_of {lim : Limits} {P : Program} {p pSearch pColl : ℕ}
    (hP : P[p]? = some (modulusBody pSearch pColl)) (hPs : P[pSearch]? = some (searchBody pColl))
    (hColl : CollSpec lim P pColl) : ModulusSpec lim P p := by
  have hSearch : SearchSpec lim P pSearch := by
    intro x μ hN hmult_pos hmult_le d hok
    refine .of_body hPs ?_
    have hnp_le : x.np ≤ x.m * x.m + 1 := by
      have := hN.envOk.primes.1 ▸ Nat.card_primesLE_le x.m; have := Nat.le_mul_self x.m; omega
    have hone : ((1 : ℕ) : ℤ) ≤ lim.word := le_word_of_le hok.word (by omega)
    have hnp : (x.np : ℤ) ≤ lim.word := le_word_of_le hok.word hnp_le
    let cand : List ℕ := (Nat.primesLE x.m).sort (· ≤ ·)
    let Inv : ℕ → State → Prop := fun t σ => ∃ (y z w : ℤ) (μ' : ℕ → ℤ), Kept μ μ' x.fr ∧
      σ = ⟨frame (x.vals ++ [(t : ℤ), (hit x.Good (cand.take t) : ℕ), y, z, w]), μ'⟩
    let tChk := 45 + (tColl x.X₁.len x.V + tColl x.X₂.len x.V + tColl x.X₃.len x.V)
    unfold searchBody
    refine Ends.setToThen 0 ?_ (hT := by simp [tSearch])
    refine Ends.next _ (Ends.for Inv x.np (tChk + 22) ?_ ?_ ?_
      (fun _ _ _ _ ⟨_, _, _, _, _, h⟩ => by subst h; simp) (hT := le_rfl))
      (by simp [tSearch, tChk]; ring_nf; omega)
    · exact ⟨0, 0, 0, μ, .refl, by rw [update_frame_setLocal, ← frame_append_zeros _ 3]; rfl⟩
    · rintro t _ ht - ⟨y, z, w, μ', kept, rfl⟩
      have hN' := hN.kept kept
      have htl : t < cand.length := by rw [Finset.length_sort, ← hN.envOk.primes.1]; exact ht
      have hprime : ∀ q ∈ cand, q.Prime ∧ q ≤ x.m := fun q hq => by
        rw [Finset.mem_sort, Nat.mem_primesLE] at hq; exact ⟨hq.2, hq.1⟩
      obtain ⟨hqp, hqm⟩ := hprime cand[t] (List.getElem_mem htl)
      have hread : μ' (x.pr + t) = (cand[t] : ℕ) := SegN.getElem hN'.envOk.primes.2 htl
      have hsucc : hit x.Good (cand.take (t + 1)) = if hit x.Good (cand.take t) = 0 then
          (if x.Good cand[t] then cand[t] else 0) else hit x.Good (cand.take t) := by
        unfold hit; rw [List.take_succ_eq_append_getElem htl, List.find?_append]
        cases hf : (cand.take t).find? fun q => decide (x.Good q) with
        | none => by_cases hq : x.Good cand[t] <;> simp [hq]
        | some q => have := (hprime q (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))).1.ne_zero; simp [this]
      have hMo : x.mult * cand[t] ≤ x.m * x.m := Nat.mul_le_mul hmult_le hqm
      have hM1 : 1 ≤ x.mult * cand[t] := Nat.mul_pos hmult_pos hqp.one_le
      have hMw : (x.mult : ℤ) * cand[t] ≤ lim.word := by exact_mod_cast le_word_of_le (y := x.mult * cand[t]) hok.word (by omega)
      have hMpos : (1 : ℤ) ≤ (x.mult : ℤ) * cand[t] := by exact_mod_cast hM1
      have hw := hok.space; have hcells := hok.cells; have hpr := hN.envOk.belowPr
      have hprod : ∀ l ≤ x.n, (l : ℤ) ^ 2 * x.np ≤ lim.word := fun l hl => by
        simpa using mul_le_word (x := l ^ 2) (z := 1) hok.word (Nat.pow_le_pow_left (by omega) 2) hnp_le (by omega)
      have hcok : ∀ {l}, l ≤ x.n → (collNeed l x.V (x.mult * cand[t])).Ok lim x.fr (d + 1) := fun hl =>
        hok.mono (wordNeed_mono hl hMo) (by simp only [collNeed, searchNeed]; omega)
          (by simp only [collNeed, searchNeed]; omega)
      light_set (x.mult * cand[t] : ℕ) using hread
      light_set 1
      change Ends _ _ _ _ ⟨frame (x.vals ++ [(t : ℤ), (hit x.Good (cand.take t) : ℕ),
        (x.mult * cand[t] : ℕ), z, 1]), μ'⟩ _ _
      light_piece (check_ends hColl (hN'.set₁.bucket hN'.envOk hM1 hMo) (hcok hN'.set₁.le) (hprod _ hN'.set₁.le))
        with _ ⟨μ₁, kept₁, rfl⟩
      have hN₁ := hN'.kept kept₁
      light_piece (check_ends hColl (hN₁.set₂.bucket hN₁.envOk hM1 hMo) (hcok hN'.set₂.le) (hprod _ hN'.set₂.le))
        with _ ⟨μ₂, kept₂, rfl⟩
      have hN₂ := hN₁.kept kept₂
      light_piece (check_ends hColl (hN₂.set₃.bucket hN₂.envOk hM1 hMo) (hcok hN'.set₃.le) (hprod _ hN'.set₃.le))
        with _ ⟨μ₃, kept₃, rfl⟩
      have hkept' := kept₁.trans (kept₂.trans kept₃)
      have hread' : μ₃ (x.pr + t) = (cand[t] : ℕ) := (hkept' _ (by omega)).trans hread
      refine Eq.mp (congrArg (fun l => Ends lim P d _ ⟨l, μ₃⟩ _ _)
        (show frame (x.vals ++ [(t : ℤ), (hit x.Good (cand.take t) : ℕ), (x.mult * cand[t] : ℕ),
            coll x.X₃.set (x.mult * cand[t]), if x.Good cand[t] then 1 else 0]) = _ by
          by_cases h₁ : coll x.X₁.set (x.mult * cand[t]) * x.np ≤ x.b₁ <;>
            by_cases h₂ : coll x.X₂.set (x.mult * cand[t]) * x.np ≤ x.b₂ <;>
            by_cases h₃ : coll x.X₃.set (x.mult * cand[t]) * x.np ≤ x.b₃ <;>
            simp [update_frame_setLocal, SearchArgs.Good, h₁, h₂, h₃])) ?_
      refine Ends.mono (?_ : Ends lim P d _ _ 13 _) (by light_time [tChk]) fun _ h => h
      by_cases hg : x.Good cand[t]
      · simp only [if_pos hg]
        refine Ends.iteLast (fun _ => Ends.iteLast (fun hfirst => ?_) (fun hlater => ?_))
          (fun h => absurd h (by simp))
        · have hz : hit x.Good (cand.take t) = 0 := by simpa using hfirst
          exact Ends.setTo (cand[t] : ℤ) ⟨by simp, _, _, _, μ₃, kept.trans hkept',
            by rw [update_frame_setLocal, hsucc, if_pos hz, if_pos hg]; rfl⟩ (by light_side [hread'])
        · have hp : ¬ hit x.Good (cand.take t) = 0 := by simpa using hlater
          exact Ends.skip ⟨by simp, _, _, _, μ₃, kept.trans hkept',
            by rw [update_frame_setLocal, hsucc, if_neg hp]; rfl⟩
      · simp only [if_neg hg]
        refine Ends.iteLast (fun h => absurd h (by simp)) (fun _ => Ends.skip ?_)
        refine ⟨by simp, (x.mult * cand[t] : ℕ), coll x.X₃.set (x.mult * cand[t]), 0, μ₃, kept.trans hkept', ?_⟩
        rw [update_frame_setLocal, hsucc]; by_cases hz : hit x.Good (cand.take t) = 0 <;> simp [hz, hg]
    · rintro _ - ⟨y, z, w, μ', kept, rfl⟩
      have hpick : pick {q ∈ Nat.primesLE x.m | x.Good q} = if hit x.Good cand = 0 then 1 else hit x.Good cand := by
        unfold hit; dsimp only [cand]
        cases hf : ((Nat.primesLE x.m).sort (· ≤ ·)).find? fun q => decide (x.Good q) with
        | none =>
          have he : ({q ∈ Nat.primesLE x.m | x.Good q} : Finset ℕ) = ∅ :=
            Finset.filter_eq_empty_iff.2 fun q hq => by simpa using List.find?_eq_none.1 hf q ((Finset.mem_sort _).2 hq)
          simp [pick, he]
        | some q =>
          obtain ⟨hq, as, bs, hl, has⟩ := List.find?_eq_some_iff_append.1 hf
          have hqQ : q ∈ Nat.primesLE x.m := (Finset.mem_sort (· ≤ ·)).1 (by rw [hl]; simp)
          have hmem : q ∈ ({r ∈ Nat.primesLE x.m | x.Good r} : Finset ℕ) := by simp [hqQ, by simpa using hq]
          have hne : ({r ∈ Nat.primesLE x.m | x.Good r} : Finset ℕ).Nonempty := ⟨q, hmem⟩
          have hsorted := Finset.pairwise_sort (Nat.primesLE x.m) (· ≤ ·)
          rw [hl, List.pairwise_append] at hsorted
          have hmin : ({r ∈ Nat.primesLE x.m | x.Good r} : Finset ℕ).min' hne = q := by
            refine le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ fun y hy => ?_)
            obtain ⟨hyQ, hyg⟩ := Finset.mem_filter.1 hy
            rcases List.mem_append.1 (hl ▸ (Finset.mem_sort _).2 hyQ) with hb | hf'
            · exact absurd hyg (by simpa using has y hb)
            · rcases List.mem_cons.1 hf' with rfl | ha
              · exact le_rfl
              · exact (List.pairwise_cons.1 hsorted.2.1).1 y ha
          simp [pick, hne, hmin, (Nat.prime_of_mem_primesLE hqQ).ne_zero]
      rw [List.take_of_length_le (by rw [Finset.length_sort, hN.envOk.primes.1])]
      generalize hit x.Good cand = found at *
      refine Ends.iteLast (fun hnone => ?_) (fun hsome => ?_) (hT := by simp [tSearch, tChk]; ring_nf; omega)
      · exact Ends.setTo 1 ⟨by simp [hpick, show found = 0 by simpa using hnone], kept⟩
          (hT := by simp [tSearch, tChk]; ring_nf; omega)
      · exact Ends.setTo found ⟨by simp [hpick, show found ≠ 0 by simpa using hsome], kept⟩
          (hT := by simp [tSearch, tChk]; ring_nf; omega)
  intro a Λ μ hN hΛ d hok
  refine .of_body hP ?_
  have hone : ((1 : ℕ) : ℤ) ≤ lim.word := le_word_of_le hok.word (by omega)
  have hcard := hN.envOk.primes.1
  unfold modulusBody
  refine Ends.iteLast (fun hnone => ?_) (fun hsome => ?_) (hT := by simp [tModulus])
  · have hempty : Nat.primesLE a.m = ∅ := Finset.card_eq_zero.1 (by have : a.np = 0 := (by simpa using hnone); omega)
    exact Ends.setTo 1 ⟨by simp [modulus, firstP, secondP, pick, hempty], .refl⟩ (hT := by simp [tModulus])
  · have hm : 1 ≤ a.m := by
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < #(Nat.primesLE a.m) by have : a.np ≠ 0 := (by simpa using hsome); omega)
      exact (Nat.prime_of_mem_primesLE hq).one_le.trans (Nat.le_of_mem_primesLE hq)
    have hdepth := hok.depth; simp only [modulusNeed] at hdepth
    have hokS : (searchNeed a.n a.V a.m).Ok lim a.fr (d + 1) :=
      hok.mono le_rfl le_rfl (by simp only [searchNeed, modulusNeed]; omega)
    have hpickB : ∀ {T : Finset ℕ}, T ⊆ Nat.primesLE a.m → 1 ≤ pick T ∧ pick T ≤ a.m := fun {T} hT => by
      unfold pick; split_ifs with h
      · have := Nat.mem_primesLE.1 (hT (Finset.min'_mem T h)); exact ⟨this.2.one_le, this.1⟩
      · exact ⟨le_rfl, hm⟩
    obtain ⟨p₁, hp₁⟩ : ∃ p₁, p₁ = firstP (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set := ⟨_, rfl⟩
    obtain ⟨p₂, hp₂⟩ : ∃ p₂, p₂ = secondP (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set p₁ := ⟨_, rfl⟩
    obtain ⟨hp₁_pos, hp₁_le⟩ : 1 ≤ p₁ ∧ p₁ ≤ a.m := by rw [hp₁, firstP]; exact hpickB (Finset.filter_subset _ _)
    obtain ⟨-, hp₂_le⟩ : 1 ≤ p₂ ∧ p₂ ≤ a.m := by rw [hp₂, secondP]; exact hpickB (Finset.filter_subset _ _)
    have hp₁_sq : p₁ ≤ a.m * a.m := hp₁_le.trans (Nat.le_mul_self a.m)
    have h3m : ∀ {L' x : ℕ}, L' ≤ a.V + 2 → x ≤ (a.n + 1) ^ 2 → 0 ≤ 3 * (L' : ℤ) * x ∧ 3 * (L' : ℤ) * x ≤ lim.word :=
      fun {L' x} hL' hx => by
        have h := mul_le_word (y := 1) (z := 3 * L') hok.word hx (by omega) (by omega)
        push_cast at h; exact ⟨by positivity, by linarith⟩
    have h3sq : ∀ {l : ℕ}, l ≤ a.n → (0 ≤ 3 * (Λ : ℤ) * l ∧ 3 * (Λ : ℤ) * l ≤ lim.word) ∧
        0 ≤ 3 * (Λ : ℤ) * l * l ∧ 3 * (Λ : ℤ) * l * l ≤ lim.word := fun {l} hl => by
      have hsq : l * l ≤ (a.n + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h := h3m hΛ hsq; push_cast at h; rw [← mul_assoc] at h
      exact ⟨h3m hΛ ((Nat.le_mul_self l).trans hsq), h⟩
    have h3c : ∀ {s l : ℕ} {S : Finset ℤ}, SetAt μ s l S → l ≤ a.n →
        0 ≤ 3 * (Λ : ℤ) * coll S p₁ ∧ 3 * (Λ : ℤ) * coll S p₁ ≤ lim.word := fun {s l S} hS hl =>
      h3m hΛ ((coll_le_sq S p₁).trans (by rw [hS.card]; exact Nat.pow_le_pow_left (by omega) 2))
    have hthree := h3m (L' := 1) (by omega) (Nat.one_le_pow 2 (a.n + 1) (by omega))
    have hlam := h3m hΛ (Nat.one_le_pow 2 (a.n + 1) (by omega))
    have hlen₁ := h3sq hN.set₁.le; have hlen₂ := h3sq hN.set₂.le; have hlen₃ := h3sq hN.set₃.le
    have hcoll₁ := h3c hN.set₁.set hN.set₁.le; have hcoll₂ := h3c hN.set₂.set hN.set₂.le
    have hcoll₃ := h3c hN.set₃.set hN.set₃.le
    have hprod : 0 ≤ (p₁ : ℤ) * p₂ ∧ (p₁ : ℤ) * p₂ ≤ lim.word := ⟨by positivity, by
      exact_mod_cast le_word_of_le (y := p₁ * p₂) hok.word ((Nat.mul_le_mul hp₁_le hp₂_le).trans (by omega))⟩
    have hokC : ∀ {l : ℕ}, l ≤ a.n → (collNeed l a.V p₁).Ok lim a.fr (d + 1) := fun hl =>
      hok.mono (wordNeed_mono hl hp₁_sq) (by simp only [collNeed, modulusNeed]; omega)
        (by simp only [collNeed, modulusNeed]; omega)
    have hS1 : Meets lim P pSearch (d + 1)
        (SearchArgs.mk a 1 (3 * Λ * a.X₁.len * a.X₁.len) (3 * Λ * a.X₂.len * a.X₂.len) (3 * Λ * a.X₃.len * a.X₃.len)).vals
        μ (tSearch a.np a.X₁.len a.X₂.len a.X₃.len a.V) fun r μ' => r = (p₁ : ℤ) ∧ Kept μ μ' a.fr :=
      (hSearch ⟨a, 1, 3 * Λ * a.X₁.len * a.X₁.len, 3 * Λ * a.X₂.len * a.X₂.len, 3 * Λ * a.X₃.len * a.X₃.len⟩
        μ hN le_rfl hm (d + 1) hokS).mono le_rfl (by
        rintro _ _ ⟨rfl, kept⟩
        exact ⟨by rw [hp₁]; simp only [firstP, SearchArgs.Good, one_mul, ← hcard, hN.set₁.set.card, hN.set₂.set.card,
          hN.set₃.set.card, sq, mul_assoc], kept⟩)
    unfold tModulus
    light_call hS1 with _ μ₁ ⟨rfl, kept₁⟩
    have hN₁ := hN.kept kept₁
    light_call (hColl (d + 1) _ _ _ _ _ _ _ _ μ₁ (hN₁.set₁.bucket hN₁.envOk hp₁_pos hp₁_sq) (hokC hN.set₁.le))
      with _ μ₂ ⟨rfl, kept₂⟩
    have hN₂ := hN₁.kept kept₂
    light_call (hColl (d + 1) _ _ _ _ _ _ _ _ μ₂ (hN₂.set₂.bucket hN₂.envOk hp₁_pos hp₁_sq) (hokC hN.set₂.le))
      with _ μ₃ ⟨rfl, kept₃⟩
    have hN₃ := hN₂.kept kept₃
    light_call (hColl (d + 1) _ _ _ _ _ _ _ _ μ₃ (hN₃.set₃.bucket hN₃.envOk hp₁_pos hp₁_sq) (hokC hN.set₃.le))
      with _ μ₄ ⟨rfl, kept₄⟩
    change Ends _ _ _ _ ⟨frame (a.modulusVals Λ ++ [(p₁ : ℤ), 0, coll a.X₁.set p₁, coll a.X₂.set p₁, coll a.X₃.set p₁]), μ₄⟩ _ _
    have hN₄ := hN₃.kept kept₄
    have hS2 : Meets lim P pSearch (d + 1)
        (SearchArgs.mk a p₁ (3 * Λ * coll a.X₁.set p₁) (3 * Λ * coll a.X₂.set p₁) (3 * Λ * coll a.X₃.set p₁)).vals
        μ₄ (tSearch a.np a.X₁.len a.X₂.len a.X₃.len a.V) fun r μ' => r = (p₂ : ℤ) ∧ Kept μ₄ μ' a.fr :=
      (hSearch ⟨a, p₁, 3 * Λ * coll a.X₁.set p₁, 3 * Λ * coll a.X₂.set p₁, 3 * Λ * coll a.X₃.set p₁⟩
        μ₄ hN₄ hp₁_pos hp₁_le (d + 1) hokS).mono le_rfl (by
        rintro _ _ ⟨rfl, kept⟩
        exact ⟨by rw [hp₂]; simp only [secondP, SearchArgs.Good, ← hcard], kept⟩)
    light_call hS2 with _ μ₅ ⟨rfl, kept₅⟩
    light_set ((p₁ : ℤ) * p₂)
    exact ⟨by simp [modulus, ← hp₁, ← hp₂], kept₁.trans (kept₂.trans (kept₃.trans (kept₄.trans kept₅)))⟩

end Light.Sec3.ChanHe
