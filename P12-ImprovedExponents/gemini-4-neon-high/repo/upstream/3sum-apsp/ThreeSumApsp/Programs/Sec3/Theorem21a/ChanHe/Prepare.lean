module

public import ThreeSumApsp.Lang.Lib.Copy
public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.HostContracts

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

def prepBody (pPrimes pFill pCopy pSort pDistinct pBits : ℕ) : Stmt :=
  .set 6 (v 5 +' k 6) ;; .set 7 (v 3 *' v 3) ;; .set 8 (v 6 +' v 3) ;; .set 9 (v 8 +' v 7) ;;
  .set 10 (v 9 +' v 0) ;; .set 11 (v 10 +' v 0) ;; .set 12 (v 11 +' v 0) ;;
  .set 13 (v 12 +' v 0 *' v 2) ;; .set 14 (v 13 +' k 3 *' v 0) ;; .set 15 (v 14 +' v 0) ;;
  .set 16 (v 15 +' k 1) ;;
  .call pPrimes [v 3, v 6, v 16] 17 ;;
  .call pFill [v 8, v 7, k 0] 18 ;;
  .call pCopy [v 4, v 9, v 0] 18 ;;
  .call pSort [v 0, v 9, v 16] 18 ;;
  .call pDistinct [v 0, v 9, v 10, v 11] 19 ;;
  .call pBits [v 19, v 10, v 1, v 2, v 12, v 16] 18 ;;
  .store (v 5) (v 1) ;; .store (v 5 +' k 1) (v 3) ;; .store (v 5 +' k 2) (v 2) ;;
  .store (v 5 +' k 3) (v 17) ;; .store (v 5 +' k 4) (v 6) ;; .store (v 5 +' k 5) (v 8) ;;
  .store (v 15) (k 0) ;; .set 0 (v 19)

private abbrev prepL (a : Map) (V x : ℕ) (t : List ℤ) : List ℤ :=
  [(a.n : ℤ), V, a.Λ, a.m, x, a.b, a.pr, ((a.m * a.m : ℕ) : ℤ), a.cnt, a.srt, a.val, a.mul, a.bt, a.A,
    a.tw, a.one, a.top] ++ t

theorem prep_spec {lim : Limits} {P : Program} {p pPrimes pFill pCopy pSort pDistinct pBits : ℕ}
    (hP : P[p]? = some (prepBody pPrimes pFill pCopy pSort pDistinct pBits))
    (hPr : PrimesSpec lim P pPrimes) (hFi : P[pFill]? = some fillBody)
    (hCo : P[pCopy]? = some copyBody) (hSo : SortSpec lim P pSort)
    (hDi : DistinctSpec lim P pDistinct) (hBi : BitsSpec lim P pBits) : PrepSpec lim P p := by
  intro d a V x X μ C hseg
  refine Meets.of_body hP ?_
  have hmap := a.layout; have hlen := C.len; have hbelow := C.below
  have hw := C.ok.space; have hcells := C.ok.cells; have hword := C.ok.word; have hdepth := C.ok.depth
  simp only [prepNeed] at hcells hword hdepth
  push_cast at hword
  have hsq1 : (0 : ℤ) ≤ ((a.m : ℤ) + 1) ^ 2 := by positivity
  have hsq2 : (0 : ℤ) ≤ (a.m : ℤ) * a.m := by positivity
  have hsq3 : (0 : ℤ) ≤ (a.n : ℤ) * a.Λ := by positivity
  have hnp := Nat.card_primesLE_le a.m
  unfold tPrep prepBody
  light_set a.pr using Map.pr; light_set (a.m * a.m : ℕ); light_set a.cnt using Map.cnt
  light_set a.srt using Map.srt; light_set a.val using Map.val; light_set a.mul using Map.mul
  light_set a.bt using Map.bt; light_set a.A using Map.A; light_set a.tw using Map.tw
  light_set a.one using Map.one; light_set a.top using Map.top
  change Ends _ _ _ _ ⟨frame (prepL a V x []), μ⟩ _ _
  have hokP : (primesNeed a.m).Ok lim a.top (d + 1) := by
    have : a.m + 1 ≤ (a.m + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    refine C.ok.mono ?_ ?_ ?_ <;> simp only [primesNeed, prepNeed] <;> omega
  light_call (hPr (d + 1) a.top a.m a.pr μ (by omega) hokP) with _ μ₁ ⟨rfl, hprimes₁, hkept₁⟩
  light_call (fill_meets (μ := μ₁) (dst := a.cnt) (n := a.m * a.m) (x := 0) hFi hw (by omega))
    with r₂ μ₂ ⟨hzero₂, hkept₂⟩
  have hpr₂ : PrimesAt μ₂ a.pr #(Nat.primesLE a.m) a.m :=
    ⟨rfl, hprimes₁.of_sameOutside hkept₂ (.inl (by rw [List.length_map, length_sort]; omega))⟩
  have hz₂ : ZeroAt μ₂ a.cnt (a.m * a.m) := fun i hi => by rw [hzero₂ i (by simpa using hi)]; simp
  have hk₁₂ : SameOn (fun c => c < a.top ∧ Outside a.pr (a.m + a.m * a.m) c) μ μ₂ :=
    hkept₁.then hkept₂ fun _ hc => ⟨⟨hc.1, by omega⟩, by omega⟩
  have hseg₂ : Seg μ₂ x X := hseg.of_sameOn hk₁₂ fun _ hi => ⟨by omega, by omega⟩
  have hroom : a.srt + X.length ≤ lim.space := by omega
  light_call (copy_meets (μ := μ₂) (src := x) (dst := a.srt) (n := X.length) hCo hw
    (by omega) hroom (.inl (by omega))) with _ μ₃ ⟨hcells₃, hkept₃⟩
  have hcopy : Seg μ₃ a.srt X := fun i hi => (hcells₃ i hi).trans (hseg₂ i hi)
  have hokS : (sortNeed X.length V).Ok lim a.top (d + 1) := by
    rw [hlen]; refine C.ok.mono ?_ ?_ ?_ <;> simp only [sortNeed, prepNeed] <;> omega
  have hts : tSort X.length = tSort a.n := by rw [hlen]
  light_call (hSo (d + 1) a.top a.srt V X μ₃ hcopy C.bounded (by omega) hokS)
    with r₄ μ₄ ⟨⟨Ls, hLs, hperm, hsorted⟩, hkept₄⟩
  change Ends _ _ _ _ ⟨frame (prepL a V x [(#(Nat.primesLE a.m) : ℤ), r₄]), μ₄⟩ _ _
  refine Ends.mono (?_ : Ends lim P d _ _ (tDistinct a.n + tBits a.n a.Λ + 80) _) (by light_time) fun _ h => h
  have hLsLen : Ls.length = a.n := hperm.length_eq.trans hlen
  have hLsV : AbsLe Ls V := fun e he => C.bounded e (hperm.mem_iff.1 he)
  have htd : tDistinct Ls.length = tDistinct a.n := by rw [hLsLen]
  light_call (hDi (d + 1) a.srt a.val a.mul Ls μ₄ ⟨hsorted, hLs, .inl (by omega), .inl (by omega),
    .inl (by omega), by omega, by omega, by omega, hw, by omega⟩)
    with _ μ₅ ⟨⟨D, rfl, hDn, hDv, hsegD, hsegM⟩, hkept₅⟩
  have hvalues := Values.of_perm hlen hperm hDn hDv
  have hDle := hvalues.length_le
  have hrows := Nat.mul_le_mul_right a.Λ hDle
  have hDV : AbsLe D V := fun e he => hLsV e (List.mem_toFinset.1 (hDv ▸ List.mem_toFinset.2 he))
  have htb : tBits D.length a.Λ ≤ tBits a.n a.Λ :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hDle) _) _
  have hpow1 : 2 * V < 2 ^ a.Λ := C.digits ▸ Nat.lt_pow_succ_log_self (by norm_num) _
  have hpow2 : 2 ^ a.Λ ≤ 4 * V + 4 := by
    rw [C.digits, Lam, pow_succ]; have := Nat.pow_log_le_self 2 (x := 2 * V) (by have := C.bound_pos; omega); omega
  light_call (hBi (d + 1) a.top a.val a.bt V a.Λ D μ₅
    ⟨hDV, hpow1, hpow2, hsegD, .inl (by omega), by omega, by omega, hw, by omega⟩)
    with r₆ μ₆ ⟨hsegB, hkept₆⟩
  change Ends _ _ _ _ ⟨frame (prepL a V x [(#(Nat.primesLE a.m) : ℤ), r₆, D.length]), μ₆⟩ _ _
  light_store a.b V; light_store (a.b + 1) a.m; light_store (a.b + 2) a.Λ
  light_store (a.b + 3) (#(Nat.primesLE a.m) : ℕ); light_store (a.b + 4) a.pr; light_store (a.b + 5) a.cnt
  light_store a.one 0; light_set (D.length : ℕ)
  dsimp only
  set μ₇ := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update μ₆ a.b V) (a.b + 1) a.m) (a.b + 2) a.Λ)
    (a.b + 3) (#(Nat.primesLE a.m) : ℕ)) (a.b + 4) a.pr) (a.b + 5) a.cnt) a.one 0
  have htail : SameOn (fun c => Outside a.b 6 c ∧ c ≠ a.one) μ₆ μ₇ := by
    rintro c ⟨hoff, hone⟩; simp only [μ₇, Function.update_apply]; split_ifs <;> first | rfl | omega
  have hlate : SameOn (· < a.srt) μ₂ μ₆ :=
    (hkept₃.then hkept₄ (K := (· < a.srt)) fun _ hc => ⟨by omega, by omega, by omega⟩).then
      (hkept₅.then hkept₆ (K := (· < a.val)) fun _ hc => ⟨⟨by omega, by omega⟩, by omega⟩) fun _ hc => ⟨hc, by omega⟩
  have htables : SameOn (fun c => a.pr ≤ c ∧ c < a.srt) μ₂ μ₇ :=
    hlate.then htail fun _ hc => ⟨hc.2, by omega, by omega⟩
  have hlenB := length_bitTable V a.Λ D
  have hctx : CtxAt μ₇ a.cx V a.m a.Λ #(Nat.primesLE a.m) a.pr a.cnt := by
    have hbase : a.b ≠ a.one := by omega
    have hone : ∀ i < 6, a.b + i ≠ a.one := fun _ _ => by omega
    simp [μ₇, CtxAt, seg_cons, Map.cx, Nat.add_assoc, hbase, hone]
  refine ⟨⟨D, _, by simp, hvalues,
    (hsegM.of_sameOutside hkept₆ (.inl (by simp; omega))).of_sameOn htail fun _ hi => ⟨by simp at hi; omega, by simp at hi; omega⟩,
    by simp [μ₇],
    { lenD := rfl, nd_le := hDle, nodup := hvalues.nodup
      bdd := fun e he => hDV e (List.mem_toFinset.1 he)
      segVal := (hsegD.of_sameOutside hkept₆ (.inl (by omega))).of_sameOn htail fun _ hi => ⟨by omega, by omega⟩
      segBt := hsegB.of_sameOn htail fun _ hi => ⟨by omega, by omega⟩
      ctx := hctx
      primes := ⟨rfl, hpr₂.2.of_sameOn htables fun _ hi => by rw [List.length_map, length_sort] at hi; exact ⟨by omega, by omega⟩⟩
      zero := fun i hi => by dsimp only [Map.front] at hi ⊢; exact (htables _ ⟨by omega, by omega⟩).trans (hz₂ i hi)
      belowVal := by dsimp only [Map.front]; omega
      belowBt := by dsimp only [Map.front]; omega
      belowCx := by dsimp only [Map.front]; omega
      belowPr := by dsimp only [Map.front]; omega
      belowCnt := by dsimp only [Map.front]; omega
      belowA := by dsimp only [Map.front]; omega
      apartVal := .inr (by dsimp only [Map.front]; omega)
      apartBt := .inr (by dsimp only [Map.front]; omega)
      apartCx := .inr (by dsimp only [Map.front]; omega)
      apartPr := .inr (by dsimp only [Map.front]; omega)
      apartCnt := .inr (by dsimp only [Map.front]; omega)
      cntVal := .inr (by dsimp only [Map.front]; omega)
      cntCx := .inl (by dsimp only [Map.front]; omega)
      cntPr := .inl (by dsimp only [Map.front]; omega) }⟩,
    (hk₁₂.then hlate fun _ hc => ⟨⟨by omega, by omega⟩, by omega⟩).then htail fun _ hc => ⟨hc, by omega, by omega⟩⟩

end Light.Sec3.ChanHe
