module

public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.HostContracts
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Round

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

def coreTail (pGrid pTwice pZero pNodes : ℕ) : Stmt :=
  .call pGrid [v 9, v 11, v 13, v 5, v 14, v 0, v 7, v 8, v 17] 18 ;;
  .call pTwice [v 9, v 11, v 12, v 15] 19 ;;
  .call pNodes [v 7, v 15, v 19, v 16, k 1, v 11, v 9, v 8, v 17] 20 ;;
  .call pZero [v 9, v 11, v 12] 21 ;;
  .call pNodes [v 7, v 16, v 21, v 16, k 1, v 16, k 1, v 8, v 17] 22 ;;
  .ite (k 0 <' v 18 +' v 20 +' v 22) (.set 0 (k 1)) (.set 0 (k 0))

def coreBody (pParams pPrep pGrid pTwice pZero pNodes : ℕ) : Stmt :=
  .call pParams [v 0, v 1, v 3] 4 ;;
  .set 5 (M (v 3)) ;; .set 6 (M (v 3 +' k 1)) ;; .set 7 (M (v 3 +' k 2)) ;; .set 8 (v 3 +' k 3) ;;
  .call pPrep [v 0, v 1, v 5, v 6, v 2, v 8] 9 ;;
  .set 10 (v 8 +' k 6 +' v 6 +' v 6 *' v 6) ;;
  .set 11 (v 10 +' v 0) ;; .set 12 (v 11 +' v 0) ;; .set 13 (v 12 +' v 0) ;;
  .set 14 (v 13 +' v 0 *' v 5) ;; .set 15 (v 14 +' k 3 *' v 0) ;;
  .set 16 (v 15 +' v 0) ;; .set 17 (v 16 +' k 1) ;;
  coreTail pGrid pTwice pZero pNodes

private abbrev coreL (a : Map) (V f nd x b : ℕ) (u : ℤ) (t : List ℤ) : List ℤ :=
  [(a.n : ℤ), V, x, b, u, a.Λ, a.m, f, a.b, nd, a.srt, a.val, a.mul, a.bt, a.A, a.tw, a.one, a.top] ++ t

private theorem coreTail_ends {lim : Limits} {P : Program} {pGrid pTwice pZero pNodes d U x b f : ℕ}
    {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need} {a : Map} {X D C : List ℤ} {μ μ₂ : ℕ → ℤ} {unread : ℤ}
    (hGrid : GridSpec lim P pGrid T r) (hTwice : TwiceSpec lim P pTwice)
    (hZero : ZeroThreeSpec lim P pZero) (hNodes : NodesSpec lim P pNodes T r)
    (hn : 1 ≤ a.n) (hU : 1 ≤ U) (hΛ : a.Λ = Lam (2 * U)) (hb : a.b = b + 3)
    (hcards : (Nat.primesLE a.m).Nonempty) (hm1 : 1 ≤ a.m)
    (hx : ∀ i, |vecOf a.n X i| ≤ (U : ℤ)) (hvalues : Values a.n X D C)
    (hmul : Seg μ₂ a.mul C) (hone : μ₂ a.one = 0) (hfront : FrontMem μ₂ (a.front (2 * U) D))
    (hkept_b : Kept μ μ₂ b)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hcells : a.top + (nodesNeed r a.n (2 * U) a.m f).cells ≤ lim.space)
    (hword : ((nodesNeed r a.n (2 * U) a.m f).word : ℤ) + 8 * (2 * U : ℕ) + 4 * a.n + 64 ≤ lim.word)
    (hdepth : d + (nodesNeed r a.n (2 * U) a.m f).depth + 4 ≤ lim.depth)
    (hfinal : ThreeSum (vecOf a.n X) ↔
      (∃ β < a.Λ, ∃ β' < a.Λ, ∃ v, SplitYes a.m a.Λ f (2 * U) D.toFinset β β' v) ∨
      TreeYes a.m a.Λ f (2 * U) (twiceSet (vecOf a.n X)) {0} D.toFinset ∨
      TreeYes a.m a.Λ f (2 * U) (zeroSet (vecOf a.n X)) {0} {0}) :
    Ends lim P d (coreTail pGrid pTwice pZero pNodes)
      ⟨frame (coreL a (2 * U) f D.length x b unread []), μ₂⟩
      (tGrid T a.n (2 * U) a.m #(Nat.primesLE a.m) f a.Λ + tTwice a.n +
        tTree T a.n (2 * U) a.m #(Nat.primesLE a.m) f + tZeroThree a.n +
        tTree T a.n (2 * U) a.m #(Nat.primesLE a.m) f + 54)
      fun σ' => σ'.loc 0 = flag (ThreeSum (vecOf a.n X)) ∧ Kept μ σ'.mem b := by
  set V := 2 * U with hV
  have hmap := a.layout; have hcard_le := Nat.card_primesLE_le a.m
  have hDle := hvalues.length_le
  have hlenC : C.length = D.length := by rw [hvalues.counts, List.length_map]
  have hokN : (nodesNeed r a.n V a.m f).Ok lim a.top (d + 1) := ⟨by omega, by omega, hspace, by omega⟩
  have hokG : (gridNeed r a.n V a.m f 2).Ok lim a.top (d + 1) :=
    ⟨by simp only [gridNeed]; push_cast; omega, by simp only [gridNeed]; omega, hspace, by simp only [gridNeed]; omega⟩
  have harr : ∀ {ν}, SameOn (fun q => q < a.A ∨ q = a.one) μ₂ ν →
      Seg ν a.val D ∧ Seg ν a.mul C ∧ CtxAt ν a.cx V a.m a.Λ #(Nat.primesLE a.m) a.pr a.cnt ∧
      PrimesAt ν a.pr #(Nat.primesLE a.m) a.m ∧ ZeroAt ν a.cnt (a.m * a.m) ∧ ν a.one = 0 := fun hs =>
    ⟨hfront.segVal.of_sameOn hs fun _ hi => Or.inl (by dsimp only [Map.front] at *; omega),
     hmul.of_sameOn hs fun _ hi => Or.inl (by omega),
     Seg.of_sameOn hfront.ctx hs fun _ hi => Or.inl (by simp at *; omega),
     ⟨rfl, hfront.primes.2.of_sameOn hs fun _ hi => Or.inl (by dsimp only [Map.front] at *; rw [List.length_map, Finset.length_sort] at hi; omega)⟩,
     fun _ hq => (hs _ (Or.inl (by omega))).trans (hfront.zero _ hq),
     (hs _ (Or.inr rfl)).trans hone⟩
  have hnodesM : ∀ {ν s₁ l₁ s₂ l₂ s₃ l₃ S₁ S₂ S₃}, SameOn (fun q => q < a.A ∨ q = a.one) μ₂ ν →
      SetAt ν s₁ l₁ S₁ → l₁ ≤ a.n → Bdd V S₁ → a.val ≤ s₁ → s₁ + l₁ ≤ a.top →
      SetAt ν s₂ l₂ S₂ → l₂ ≤ a.n → Bdd V S₂ → a.val ≤ s₂ → s₂ + l₂ ≤ a.top →
      SetAt ν s₃ l₃ S₃ → l₃ ≤ a.n → Bdd V S₃ → a.val ≤ s₃ → s₃ + l₃ ≤ a.top →
      Meets lim P pNodes (d + 1) [(f : ℤ), s₁, l₁, s₂, l₂, s₃, l₃, a.cx, a.top] ν
        (tTree T a.n V a.m #(Nat.primesLE a.m) f) fun res μ' =>
          res = flag (TreeYes a.m a.Λ f V S₁ S₂ S₃) ∧ Kept ν μ' a.top := by
    intro ν s₁ l₁ s₂ l₂ s₃ l₃ S₁ S₂ S₃ hs p1 hl1 hb1 hf1 hbe1 p2 hl2 hb2 hf2 hbe2 p3 hl3 hb3 hf3 hbe3
    obtain ⟨_, _, hctx, hpr, hz, _⟩ := harr hs
    exact (hNodes f ⟨⟨a.top, a.n, V, a.m, #(Nat.primesLE a.m), a.pr, a.cnt⟩, ⟨s₁, l₁, S₁⟩, ⟨s₂, l₂, S₂⟩, ⟨s₃, l₃, S₃⟩⟩
      a.Λ a.cx ν (d + 1) ⟨⟨⟨hpr, hz, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
        ⟨p1, hl1, hb1, hbe1, by dsimp only; omega⟩, ⟨p2, hl2, hb2, hbe2, by dsimp only; omega⟩,
        ⟨p3, hl3, hb3, hbe3, by dsimp only; omega⟩⟩,
        hctx, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hm1, hΛ, hcards, hokN⟩).mono
      (Nat.mul_le_mul_right _ (ChRound.treeCalls_le_pow _ _ _ _ _ _)) fun _ _ h => h
  unfold coreTail
  light_call (hGrid (a.front V D) f μ₂ hfront (d + 1) ⟨by dsimp only [Map.front]; omega, hm1, hΛ, hcards, hokG⟩)
    with r₁ μ₃ ⟨hr₁, hkept₃⟩
  have hf₃ : SameOn (fun q => q < a.A ∨ q = a.one) μ₂ μ₃ := hkept₃.mono fun _ hq => by dsimp only [Map.front]; omega
  obtain ⟨hv₃, hm₃, _, _, _, _⟩ := harr hf₃
  have htw_t : tTwice D.length ≤ tTwice a.n := by simp only [tTwice]; omega
  light_call (hTwice (d + 1) a.val a.mul a.tw V D C μ₃ ⟨hlenC, fun y hy => hfront.bdd y (List.mem_toFinset.2 hy),
    hv₃, hm₃, by omega, by omega, by omega, by omega, by omega, hspace, by omega⟩)
    with _ μ₄ ⟨rfl, hdoubles, hsame₄⟩
  have hf₄ : SameOn (fun q => q < a.A ∨ q = a.one) μ₂ μ₄ := hf₃.trans (SameOn.mono hsame₄ fun _ hq => by omega)
  obtain ⟨hv₄, _, _, _, _, ho₄⟩ := harr hf₄
  have hltw := length_twiceList_le D C
  have hone4 : SetAt μ₄ a.one 1 {0} := ⟨[0], rfl, by simpa [seg_cons] using ho₄, by simp, by simp⟩
  light_call (hnodesM hf₄ ⟨_, rfl, hdoubles, hvalues.twice.1, hvalues.twice.2⟩ (hltw.trans hDle)
    (bdd_twiceSet hx) (by omega) (by omega)
    hone4 hn (bdd_zero V) (by omega) (by omega)
    ⟨D, rfl, hv₄, hvalues.nodup, rfl⟩ hDle hfront.bdd le_rfl (by omega))
    with r₂ μ₅ ⟨hr₂, hkept₅⟩
  change Ends _ _ _ _ ⟨frame (coreL a V f D.length x b unread [r₁, (twiceList D C).length, r₂]), μ₅⟩ _ _
  have hf₅ : SameOn (fun q => q < a.A ∨ q = a.one) μ₂ μ₅ := hf₄.trans (hkept₅.mono fun _ hq => by omega)
  obtain ⟨hv₅, hm₅, _, _, _, ho₅⟩ := harr hf₅
  have hzt_t : tZeroThree D.length ≤ tZeroThree a.n := by simp only [tZeroThree]; omega
  light_call (hZero (d + 1) a.val a.mul D C μ₅ hlenC hv₅ hm₅ (by omega) (by omega) hspace (by omega))
    with _ μ₆ ⟨rfl, hμ₆⟩
  rw [hμ₆]
  have hone5 : SetAt μ₅ a.one 1 {0} := ⟨[0], rfl, by simpa [seg_cons] using ho₅, by simp, by simp⟩
  obtain ⟨l₀, hflag₀, hset₀, hl₀, hb₀, hbe₀⟩ : ∃ l : ℕ, flag (∃ q ∈ D.zip C, q.1 = 0 ∧ 3 ≤ q.2) = (l : ℤ) ∧
      SetAt μ₅ a.one l (zeroSet (vecOf a.n X)) ∧ l ≤ a.n ∧ Bdd V (zeroSet (vecOf a.n X)) ∧ a.one + l ≤ a.top := by
    by_cases h3 : 3 ≤ #{i | vecOf a.n X i = 0}
    · exact ⟨1, by rw [flag_of (hvalues.zeroThree.2 h3)]; rfl,
        by rw [zeroSet, if_pos h3]; exact hone5, hn, by rw [zeroSet, if_pos h3]; exact bdd_zero V, by omega⟩
    · exact ⟨0, by rw [flag_of_not (mt hvalues.zeroThree.1 h3)]; rfl,
        by rw [zeroSet, if_neg h3]; exact ⟨[], rfl, Seg.nil, by simp, by simp⟩,
        Nat.zero_le _, by rw [zeroSet, if_neg h3]; exact fun _ h => absurd h (by simp), by omega⟩
  rw [hflag₀]
  light_call (hnodesM hf₅ hset₀ hl₀ hb₀ (by omega) hbe₀
    hone5 hn (bdd_zero V) (by omega) (by omega) hone5 hn (bdd_zero V) (by omega) (by omega))
    with r₃ μ₇ ⟨hr₃, hkept₇⟩
  change Ends _ _ _ _ ⟨frame (coreL a V f D.length x b unread [r₁, (twiceList D C).length, r₂, l₀, r₃]), μ₇⟩ _ _
  have hf₇ : Kept μ μ₇ b := fun q hq => by
    rw [hkept₇ q (by omega), hf₅ q (Or.inl (by omega)), hkept_b q hq]
  have f1 := hr₁ ▸ flag_mem _; have f2 := hr₂ ▸ flag_mem _; have f3 := hr₃ ▸ flag_mem _
  have hsum : 0 < r₁ + r₂ + r₃ ↔ ThreeSum (vecOf a.n X) := by
    dsimp only [Map.front, FrontArgs.Yes] at hr₁
    rw [hfinal, hr₁, hr₂, hr₃]
    generalize (∃ β < a.Λ, ∃ β' < a.Λ, ∃ v, SplitYes a.m a.Λ f V D.toFinset β β' v) = q1,
      TreeYes a.m a.Λ f V (twiceSet (vecOf a.n X)) {0} D.toFinset = q2,
      TreeYes a.m a.Λ f V (zeroSet (vecOf a.n X)) {0} {0} = q3
    by_cases h1 : q1 <;> by_cases h2 : q2 <;> by_cases h3 : q3 <;> simp [flag_of, flag_of_not, *]
  refine Ends.iteLast (fun hpos => ?_) (fun hno => ?_) (by light_side)
  · exact Ends.setLast ⟨by simp only [Function.update_self]; exact (flag_of (hsum.1 (by simpa using hpos))).symm, hf₇⟩ (by simp; omega)
  · exact Ends.setLast ⟨by simp only [Function.update_self]; exact (flag_of_not fun h => (show ¬ 0 < r₁ + r₂ + r₃ by simpa using hno) (hsum.2 h)).symm, hf₇⟩ (by simp; omega)

theorem core_spec {lim : Limits} {P : Program} {p pParams pPrep pGrid pTwice pZero pNodes : ℕ}
    {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (hP : P[p]? = some (coreBody pParams pPrep pGrid pTwice pZero pNodes))
    (hParams : ParamsSpec lim P pParams) (hPrep : PrepSpec lim P pPrep)
    (hGrid : GridSpec lim P pGrid T r) (hTwice : TwiceSpec lim P pTwice)
    (hZero : ZeroThreeSpec lim P pZero) (hNodes : NodesSpec lim P pNodes T r) :
    CoreSpec lim P p T r := by
  intro d n U x b X μ hlen hXU hseg hxb hn hU hok
  refine ⟨_, hP, ?_⟩
  obtain ⟨a, ha_b, ha_n, ha_Λ, ha_m⟩ : ∃ a : Map, a.b = b + 3 ∧ a.n = n ∧ a.Λ = Lam (2 * U) ∧ a.m = mPar n (2 * U) :=
    ⟨⟨b + 3, n, Lam (2 * U), mPar n (2 * U)⟩, rfl, rfl, rfl, rfl⟩
  subst ha_n
  set V := 2 * U
  obtain ⟨f, hf⟩ : ∃ f, f = fuel a.n := ⟨_, rfl⟩
  have hmap := a.layout
  have hcards : (Nat.primesLE a.m).Nonempty := Finset.card_pos.1 (by
    have h1 := wPar_le_card_primesLE a.n V; rw [← ha_m] at h1
    have h2 : 1 ≤ wPar a.n V := Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) (Nat.succ_pos _)
    omega)
  have hm1 : 1 ≤ a.m := (Finset.card_pos.2 hcards).trans_le (Nat.card_primesLE_le a.m)
  have hx : ∀ i, |vecOf a.n X i| ≤ (U : ℤ) := fun i => by
    have hi : i.val < X.length := by rw [hlen]; exact i.isLt
    simp only [vecOf, List.getD_eq_getElem _ _ hi]; exact hXU.getElem hi
  have hX : AbsLe X V := fun y hy => (hXU y hy).trans (by omega)
  have hfinal : ThreeSum (vecOf a.n X) ↔
      (∃ β < a.Λ, ∃ β' < a.Λ, ∃ v, SplitYes a.m a.Λ f V (univ.image (vecOf a.n X)) β β' v) ∨
      TreeYes a.m a.Λ f V (twiceSet (vecOf a.n X)) {0} (univ.image (vecOf a.n X)) ∨
      TreeYes a.m a.Λ f V (zeroSet (vecOf a.n X)) {0} {0} := by
    rw [instances_correct a.n U hn (vecOf a.n X) hx, ha_Λ, ha_m, hf]
    unfold instances allNodes SplitYes TreeYes reduction
    simp only [List.mem_map, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨ν, (⟨β, hβ, β', hβ', v, -, hν⟩ | hν | hν), rfl⟩, hc⟩
      · exact Or.inl ⟨β, hβ, β', hβ', v, ν, hν, hc⟩
      · exact Or.inr (Or.inl ⟨ν, hν, hc⟩)
      · exact Or.inr (Or.inr ⟨ν, hν, hc⟩)
    · rintro (⟨β, hβ, β', hβ', v, ν, hν, hc⟩ | ⟨ν, hν, hc⟩ | ⟨ν, hν, hc⟩)
      · exact ⟨_, ⟨ν, Or.inl ⟨β, hβ, β', hβ', v, by cases v <;> simp, hν⟩, rfl⟩, hc⟩
      · exact ⟨_, ⟨ν, Or.inr (Or.inl hν), rfl⟩, hc⟩
      · exact ⟨_, ⟨ν, Or.inr (Or.inr hν), rfl⟩, hc⟩
  have htime : tParams a.n V + tPrep a.n a.Λ a.m + tGrid T a.n V a.m #(Nat.primesLE a.m) f a.Λ +
      tTwice a.n + tTree T a.n V a.m #(Nat.primesLE a.m) f + tZeroThree a.n +
      tTree T a.n V a.m #(Nat.primesLE a.m) f + 126 ≤ coreTime T a.n V := by
    rw [ha_Λ, ha_m, hf]
    set m := mPar a.n V; set np := #(Nat.primesLE m); set Λ := Lam V; set tt := tTree T a.n V m np (fuel a.n) with htt
    have htree : tt = callsB a.n * nodeOwn a.n V m np + callsB a.n * T (8 * m ^ 2) (60 * V + 40) := by
      rw [htt, tTree, tNodes_eq, callsB]; ring
    have hgrid : tGrid T a.n V m np (fuel a.n) Λ = Λ ^ 2 * (6 * tPick a.n + 2 * tt + 320) + 80 * Λ + 40 := by
      simp only [tGrid, tRow, tRound, ← htt]; ring
    have hcore : coreTime T a.n V = tParams a.n V + tPrep a.n Λ m +
        (Λ ^ 2 * (6 * tPick a.n + 2 * tt + 320) + 280 * Λ ^ 2 + 2 * tt + 6 * tPick a.n + 600) +
        tTwice a.n + tZeroThree a.n + 400 := by simp only [coreTime, coreOwn, coreCalls, inputsB, tSetup]; rw [htree]; ring
    have : Λ ≤ Λ ^ 2 := Nat.le_self_pow two_ne_zero Λ
    rw [hgrid, hcore]; omega
  have hspace := hok.space; have hcells := hok.cells; have hword := hok.word; have hdepth := hok.depth
  simp only [coreNeed, coreCells, ← ha_m, ← ha_Λ, ← hf] at hcells hword hdepth
  push_cast at hword
  have hsq : (0 : ℤ) ≤ 8 * ((a.m : ℤ) + 1) ^ 2 := by positivity
  have hsq1 : (0 : ℤ) ≤ (a.m : ℤ) * a.m := by positivity
  have hsq2 : (0 : ℤ) ≤ (a.n : ℤ) * a.Λ := by positivity
  refine Ends.mono ?_ htime fun _ h => h
  unfold coreBody
  light_call (hParams (d + 1) a.n V b μ (by omega) hspace (by rw [← ha_m]; push_cast; omega) (by omega))
    with unread μ₁ ⟨hcellsP, hsame₁⟩
  rw [← ha_m, ← ha_Λ, ← hf] at hcellsP
  have hd0 : μ₁ b = a.Λ := by simpa using hcellsP 0 (by simp)
  have hd1 : μ₁ (b + 1) = a.m := by simpa using hcellsP 1 (by simp)
  have hd2 : μ₁ (b + 2) = f := by simpa using hcellsP 2 (by simp)
  have ha1 : ((b : ℤ) + 1).toNat = b + 1 := by omega
  have ha2 : ((b : ℤ) + 2).toNat = b + 2 := by omega
  light_set a.Λ using hd0; light_set a.m using ha1, hd1; light_set f using ha2, hd2; light_set a.b using ha_b
  light_call (hPrep (d + 1) a V x X μ₁ ⟨hlen, hX, by omega, by omega, ha_Λ,
    ⟨by simp only [prepNeed]; push_cast; omega, by simp only [prepNeed]; omega, hspace,
      by simp only [prepNeed]; omega⟩⟩ (hseg.of_sameOutside hsame₁ (by omega)))
    with _ μ₂ ⟨⟨D, C, rfl, hvalues, hmul, hone, hfront⟩, hkept₂⟩
  rw [← hvalues.values] at hfinal
  have hkept_b : Kept μ μ₂ b := fun q hq => (hkept₂ q (by omega)).trans (hsame₁ q (Or.inl hq))
  light_set a.srt using Map.srt, Map.cnt, Map.pr, add_assoc
  light_set a.val using Map.val; light_set a.mul using Map.mul; light_set a.bt using Map.bt
  light_set a.A using Map.A; light_set a.tw using Map.tw; light_set a.one using Map.one; light_set a.top using Map.top
  change Ends _ _ _ _ ⟨frame (coreL a V f D.length x b unread []), μ₂⟩ _ _
  dsimp only [V] at *
  exact (coreTail_ends hGrid hTwice hZero hNodes hn hU ha_Λ ha_b hcards hm1 hx hvalues hmul hone hfront
    hkept_b hspace (by omega) (by push_cast; omega) (by omega) hfinal).mono (by light_time) fun _ h => h

end Light.Sec3.ChanHe
