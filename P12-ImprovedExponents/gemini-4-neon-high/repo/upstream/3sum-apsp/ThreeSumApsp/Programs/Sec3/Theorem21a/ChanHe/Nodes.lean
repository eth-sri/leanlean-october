module

public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.NodeMemory
public import ThreeSumApsp.Programs.Tasks
public import ThreeSumApsp.Sec3.Theorem21a.ChanHe.Sizes

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

def nodesTail (pSelf pHeavy : ℕ) : Stmt :=
  .call pHeavy [v 2, v 1, v 15, v 8, v 14, v 8 +' v 2] 20 ;;
  .call pSelf [v 0 -' k 1, v 8, v 20, v 3, v 4, v 5, v 6, v 7, v 8 +' v 2] 21 ;;
  .call pHeavy [v 4, v 3, v 15, v 8, v 14, v 8 +' v 4] 22 ;;
  .call pSelf [v 0 -' k 1, v 1, v 2, v 8, v 22, v 5, v 6, v 7, v 8 +' v 4] 23 ;;
  .call pHeavy [v 6, v 5, v 15, v 8, v 14, v 8 +' v 6] 24 ;;
  .call pSelf [v 0 -' k 1, v 1, v 2, v 3, v 4, v 8, v 24, v 7, v 8 +' v 6] 25 ;;
  .ite (k 0 <' v 19 +' v 21 +' v 23 +' v 25) (.set 0 (k 1)) (.set 0 (k 0))

def nodesBody (pSelf pMod pArr pC3 pHeavy : ℕ) : Stmt :=
  .ite (v 0 =' k 0) (.set 0 (k 0)) (
  .ite (v 2 =' k 0) (.set 0 (k 0)) (
  .ite (v 4 =' k 0) (.set 0 (k 0)) (
  .ite (v 6 =' k 0) (.set 0 (k 0)) (
    .set 9 (M (v 7)) ;; .set 10 (M (v 7 +' k 1)) ;; .set 11 (M (v 7 +' k 2)) ;;
    .set 12 (M (v 7 +' k 3)) ;; .set 13 (M (v 7 +' k 4)) ;; .set 14 (M (v 7 +' k 5)) ;;
    .call pMod [v 1, v 2, v 3, v 4, v 5, v 6, v 11, v 12, v 13, v 14, v 8] 15 ;;
    .set 16 (k 8 *' (v 10 *' v 10)) ;; .set 17 (v 8 +' v 16) ;;
    .call pArr [v 15, v 1, v 2, v 3, v 4, v 5, v 6, v 9, v 10, v 8, v 14, v 17] 18 ;;
    .call pC3 [v 16, k 60 *' v 9 +' k 40, v 8, v 17] 19 ;;
    nodesTail pSelf pHeavy))))

structure NodesCtx (lim : Limits) (P₀ R : Program) (p pMod pArr pC3 pHeavy : ℕ) (T : ℕ → ℕ → ℕ)
    (r : ℕ → ℕ → Need) : Prop where
  solver : Solves c3Task P₀ pC3 T r
  self : (P₀ ++ R)[p]? = some (nodesBody p pMod pArr pC3 pHeavy)
  modulus : ModulusSpec lim (P₀ ++ R) pMod
  array : NodeArraySpec lim (P₀ ++ R) pArr
  heavy : HeavySpec lim (P₀ ++ R) pHeavy

theorem treeCalls_le (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    treeCalls Q Λ f S₁ S₂ S₃ ≤ 3 * (nodes Q Λ f S₁ S₂ S₃).length + 1 := by
  induction f generalizing S₁ S₂ S₃ with
  | zero => simp [treeCalls]
  | succ f ih =>
    unfold treeCalls nodes; split_ifs with h
    · simp
    · simp only [List.length_cons, List.length_append]
      have := ih (ChanHe.heavy S₁ (ChanHe.modulus Q Λ S₁ S₂ S₃)) S₂ S₃
      have := ih S₁ (ChanHe.heavy S₂ (ChanHe.modulus Q Λ S₁ S₂ S₃)) S₃
      have := ih S₁ S₂ (ChanHe.heavy S₃ (ChanHe.modulus Q Λ S₁ S₂ S₃))
      omega

private abbrev nodesL (f : ℕ) (a : NodeArgs) (Λ cx : ℕ) (t : List ℤ) : List ℤ :=
  ((f + 1 : ℕ) : ℤ) :: a.sets ++ [(cx : ℤ), a.fr, a.V, a.m, Λ, a.np, a.pr, a.cnt] ++ t

private theorem nodesTail_ends {lim : Limits} {P : Program} {pSelf pHeavy f Mo Λ cx d : ℕ}
    {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need} {a : NodeArgs} {μ μ₃ : ℕ → ℤ} {rA r₀ : ℤ} {P₀ : Prop}
    (hHeavy : HeavySpec lim P pHeavy)
    (ih : ∀ a' Λ' cx' μ' d', NodesPre lim r μ' a' Λ' cx' f d' →
      Meets lim P pSelf d' ((f : ℤ) :: a'.sets ++ [(cx' : ℤ), a'.fr]) μ' (tNodes T a'.n a'.V a'.m a'.np (a'.calls Λ' f))
        fun res μ'' => res = flag (a'.Yes Λ' f) ∧ Kept μ' μ'' a'.fr)
    (H : NodesPre lim r μ a Λ cx (f + 1) d) (k₁ : Kept μ μ₃ a.fr)
    (hn : 1 ≤ a.n) (hM1 : 1 ≤ Mo) (hM : Mo ≤ a.m * a.m) (hr₀ : r₀ = flag P₀)
    (hyes : a.Yes Λ (f + 1) ↔ P₀ ∨ (a.child₁ Mo).Yes Λ f ∨ (a.child₂ Mo).Yes Λ f ∨ (a.child₃ Mo).Yes Λ f) :
    Ends lim P d (nodesTail pSelf pHeavy)
      ⟨frame (nodesL f a Λ cx [Mo, (8 * a.m ^ 2 : ℕ), (a.fr + 8 * a.m ^ 2 : ℕ), rA, r₀]), μ₃⟩
      (25 + tHeavy a.X₁.len a.V + tNodes T a.n a.V a.m a.np ((a.child₁ Mo).calls Λ f) +
        (25 + tHeavy a.X₂.len a.V + tNodes T a.n a.V a.m a.np ((a.child₂ Mo).calls Λ f)) +
        (25 + tHeavy a.X₃.len a.V + tNodes T a.n a.V a.m a.np ((a.child₃ Mo).calls Λ f)) + 12)
      fun σ' => σ'.loc 0 = flag (a.Yes Λ (f + 1)) ∧ Kept μ σ'.mem a.fr := by
  have hcells := H.ok.cells; have hdepth := H.ok.depth; have hsp := H.ok.space
  have hword : ((wordNeed a.n a.V (a.m * a.m) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast le_max_left _ _) H.ok.word
  have hwordV : 64 * ((a.V : ℤ) + 1) ≤ lim.word := by
    simpa using mul_le_word (x := 1) (y := 1) (z := 64 * (a.V + 1)) hword (Nat.one_le_pow _ _ (by omega)) (by omega) le_rfl
  simp only [nodesNeed] at hcells hdepth
  have hlevels : f ≤ f * a.n := Nat.le_mul_of_pos_right f hn
  have hsucc : (f + 1) * a.n = f * a.n + a.n := by ring
  have hokH : ∀ {l}, l ≤ a.n → (collNeed l a.V Mo).Ok lim (a.fr + l) (d + 1) := fun hl => by
    have := wordNeed_mono (V := a.V) hl hM
    refine H.ok.mono ?_ ?_ ?_ <;> simp only [nodesNeed, collNeed, modulusNeed] <;> omega
  have hokC : ∀ {l}, l ≤ a.n → (nodesNeed r a.n a.V a.m f).Ok lim (a.fr + l) (d + 1) := fun hl => by
    refine H.ok.mono ?_ ?_ ?_ <;> simp only [nodesNeed] <;> omega
  unfold nodesTail
  have hX1 := (H.mem.kept k₁).set₁; have hl1 := hX1.le
  light_call (hHeavy (d + 1) (a.fr + a.X₁.len) _ _ _ _ a.fr _ _ _ μ₃
    ((hX1.push .refl).bucket ((H.mem.kept k₁).envOk.push .refl) hM1 hM)
    ⟨le_rfl, Or.inl hX1.below, Or.inr H.mem.envOk.belowCnt⟩ (hokH hl1)) with _ μ₄ ⟨rfl, hs₁, kh₁⟩
  light_call (ih (a.child₁ Mo) Λ cx μ₄ (d + 1)
    { H with
      mem := (H.mem.kept k₁).child₁ kh₁ hs₁
      ctx := H.ctx.kept H.belowCtx (k₁.then kh₁ fun b hb => by omega)
      belowCtx := H.belowCtx.trans (Nat.le_add_right _ _), ok := hokC hl1 }) with r₁ μ₅ ⟨hr₁, (kc₁ : Kept μ₄ μ₅ (a.fr + a.X₁.len))⟩
  change Ends _ _ _ _ ⟨frame (nodesL f a Λ cx [Mo, (8 * a.m ^ 2 : ℕ), (a.fr + 8 * a.m ^ 2 : ℕ), rA, r₀, #(ChanHe.heavy a.X₁.set Mo), r₁]), μ₅⟩ _ _
  have k₂ : Kept μ μ₅ a.fr := (k₁.then kh₁ fun b hb => by omega).then kc₁ fun b hb => by omega
  have hX2 := (H.mem.kept k₂).set₂; have hl2 := hX2.le
  light_call (hHeavy (d + 1) (a.fr + a.X₂.len) _ _ _ _ a.fr _ _ _ μ₅
    ((hX2.push .refl).bucket ((H.mem.kept k₂).envOk.push .refl) hM1 hM)
    ⟨le_rfl, Or.inl hX2.below, Or.inr H.mem.envOk.belowCnt⟩ (hokH hl2)) with _ μ₆ ⟨rfl, hs₂, kh₂⟩
  light_call (ih (a.child₂ Mo) Λ cx μ₆ (d + 1)
    { H with
      mem := (H.mem.kept k₂).child₂ kh₂ hs₂
      ctx := H.ctx.kept H.belowCtx (k₂.then kh₂ fun b hb => by omega)
      belowCtx := H.belowCtx.trans (Nat.le_add_right _ _), ok := hokC hl2 }) with r₂ μ₇ ⟨hr₂, (kc₂ : Kept μ₆ μ₇ (a.fr + a.X₂.len))⟩
  change Ends _ _ _ _ ⟨frame (nodesL f a Λ cx [Mo, (8 * a.m ^ 2 : ℕ), (a.fr + 8 * a.m ^ 2 : ℕ), rA, r₀, #(ChanHe.heavy a.X₁.set Mo), r₁, #(ChanHe.heavy a.X₂.set Mo), r₂]), μ₇⟩ _ _
  refine Ends.mono (?_ : Ends lim P d _ _ (25 + tHeavy a.X₃.len a.V + tNodes T a.n a.V a.m a.np ((a.child₃ Mo).calls Λ f) + 12) _) (by light_time) fun _ h => h
  have k₃ : Kept μ μ₇ a.fr := (k₂.then kh₂ fun b hb => by omega).then kc₂ fun b hb => by omega
  have hX3 := (H.mem.kept k₃).set₃; have hl3 := hX3.le
  light_call (hHeavy (d + 1) (a.fr + a.X₃.len) _ _ _ _ a.fr _ _ _ μ₇
    ((hX3.push .refl).bucket ((H.mem.kept k₃).envOk.push .refl) hM1 hM)
    ⟨le_rfl, Or.inl hX3.below, Or.inr H.mem.envOk.belowCnt⟩ (hokH hl3)) with _ μ₈ ⟨rfl, hs₃, kh₃⟩
  light_call (ih (a.child₃ Mo) Λ cx μ₈ (d + 1)
    { H with
      mem := (H.mem.kept k₃).child₃ kh₃ hs₃
      ctx := H.ctx.kept H.belowCtx (k₃.then kh₃ fun b hb => by omega)
      belowCtx := H.belowCtx.trans (Nat.le_add_right _ _), ok := hokC hl3 }) with r₃ μ₉ ⟨hr₃, (kc₃ : Kept μ₈ μ₉ (a.fr + a.X₃.len))⟩
  change Ends _ _ _ _ ⟨frame (nodesL f a Λ cx [Mo, (8 * a.m ^ 2 : ℕ), (a.fr + 8 * a.m ^ 2 : ℕ), rA, r₀, #(ChanHe.heavy a.X₁.set Mo), r₁, #(ChanHe.heavy a.X₂.set Mo), r₂, #(ChanHe.heavy a.X₃.set Mo), r₃]), μ₉⟩ _ _
  have k₄ : Kept μ μ₉ a.fr := (k₃.then kh₃ fun b hb => by omega).then kc₃ fun b hb => by omega
  have f₀ := hr₀ ▸ flag_mem _; have f₁ := hr₁ ▸ flag_mem _; have f₂ := hr₂ ▸ flag_mem _; have f₃ := hr₃ ▸ flag_mem _
  have hsum : 0 < r₀ + r₁ + r₂ + r₃ ↔ P₀ ∨ (a.child₁ Mo).Yes Λ f ∨ (a.child₂ Mo).Yes Λ f ∨ (a.child₃ Mo).Yes Λ f := by
    rw [hr₀, hr₁, hr₂, hr₃]
    generalize P₀ = q0, (a.child₁ Mo).Yes Λ f = q1, (a.child₂ Mo).Yes Λ f = q2, (a.child₃ Mo).Yes Λ f = q3
    by_cases h0 : q0 <;> by_cases h1 : q1 <;> by_cases h2 : q2 <;> by_cases h3 : q3 <;> simp [flag_of, flag_of_not, *]
  rw [flag_congr hyes]
  refine Ends.iteLast (fun hpos => ?_) (fun hno => ?_) (by light_side)
  · exact Ends.setLast ⟨by simp only [Function.update_self]; exact (flag_of (hsum.1 (by simpa using hpos))).symm, k₄⟩ (by simp; omega)
  · exact Ends.setLast ⟨by simp only [Function.update_self]; exact (flag_of_not fun h => (show ¬ 0 < r₀ + r₁ + r₂ + r₃ by simpa using hno) (hsum.2 h)).symm, k₄⟩ (by simp; omega)

theorem nodes_spec {lim : Limits} {P₀ R : Program} {p pMod pArr pC3 pHeavy : ℕ} {T : ℕ → ℕ → ℕ}
    {r : ℕ → ℕ → Need} (C : NodesCtx lim P₀ R p pMod pArr pC3 pHeavy T r) :
    NodesSpec lim (P₀ ++ R) p T r := by
  intro f
  induction f with
  | zero =>
    intro a Λ cx μ d H
    have hzero : (0 : ℤ) ≤ lim.word := le_trans (by positivity) H.ok.space
    refine .of_body C.self (Ends.iteLast (fun _ => ?_) (fun h => absurd h (by simp))
      (hT := by simp [tNodes, treeCalls]))
    exact Ends.setTo 0 ⟨by simp [flag_of_not, TreeYes, nodes], .refl⟩ (hT := by simp [tNodes, treeCalls])
  | succ f ih =>
    intro a Λ cx μ d H
    have hzero : (0 : ℤ) ≤ lim.word := le_trans (by positivity) H.ok.space
    have h1tc : 1 ≤ a.calls Λ (f + 1) := by unfold NodeArgs.calls treeCalls; split_ifs <;> omega
    have htime60 : 60 ≤ tNodes T a.n a.V a.m a.np (a.calls Λ (f + 1)) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ h1tc)
    have hempty : (a.X₁.set = ∅ ∨ a.X₂.set = ∅ ∨ a.X₃.set = ∅) → ∀ T', 2 ≤ T' →
        Ends lim (P₀ ++ R) d (.set 0 (k 0)) ⟨frame (((f + 1 : ℕ) : ℤ) :: a.sets ++ [(cx : ℤ), a.fr]), μ⟩ T' fun σ' =>
          σ'.loc 0 = flag (a.Yes Λ (f + 1)) ∧ Kept μ σ'.mem a.fr := fun h _ _ =>
      Ends.setTo 0 ⟨by simp [flag_of_not, TreeYes, nodes, h], .refl⟩
    refine .of_body C.self (Ends.iteLast (fun h => absurd h (by simp; omega)) fun _ => ?_)
    refine Ends.iteLast (fun h => hempty (Or.inl (H.mem.set₁.set.eq_empty (by simpa using h))) _ (by light_time)) fun h₁ => ?_
    refine Ends.iteLast (fun h => hempty (Or.inr (Or.inl (H.mem.set₂.set.eq_empty (by simpa using h)))) _ (by light_time)) fun h₂ => ?_
    refine Ends.iteLast (fun h => hempty (Or.inr (Or.inr (H.mem.set₃.set.eq_empty (by simpa using h)))) _ (by light_time)) fun h₃ => ?_
    have hl₁ : a.X₁.len ≠ 0 := by simpa using h₁
    have hS : ¬ (a.X₁.set = ∅ ∨ a.X₂.set = ∅ ∨ a.X₃.set = ∅) := by
      rintro (h | h | h)
      · exact hl₁ (by rw [← H.mem.set₁.set.card, h, Finset.card_empty])
      · exact h₂ (by simp [← H.mem.set₂.set.card, h])
      · exact h₃ (by simp [← H.mem.set₃.set.card, h])
    have hn : 1 ≤ a.n := by have := H.mem.set₁.le; omega
    obtain ⟨Mo, hMo⟩ : ∃ Mo, Mo = ChanHe.modulus (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set := ⟨_, rfl⟩
    obtain ⟨hM1, hM⟩ : 1 ≤ Mo ∧ Mo ≤ a.m * a.m := by
      have := modulus_bounds H.primes (fun _ hq => Nat.prime_of_mem_primesLE hq)
        (fun _ hq => Nat.le_of_mem_primesLE hq) H.mem.set₁.bdd H.mem.set₂.bdd H.mem.set₃.bdd
      rwa [← H.lam, ← hMo, pow_two] at this
    have hcells := H.ok.cells; have hdepth := H.ok.depth
    have hword : ((wordNeed a.n a.V (a.m * a.m) : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast le_max_left _ _) H.ok.word
    simp only [nodesNeed] at hcells hdepth
    have hlevels : f ≤ f * a.n := Nat.le_mul_of_pos_right f hn
    have hsucc : (f + 1) * a.n = f * a.n + a.n := by ring
    have hsq : a.m ^ 2 = a.m * a.m := pow_two a.m
    have hone : 1 ≤ (a.n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hsp := H.ok.space
    have hwordV : 64 * ((a.V : ℤ) + 1) ≤ lim.word := by
      simpa using mul_le_word (x := 1) (y := 1) (z := 64 * (a.V + 1)) hword hone (by omega) le_rfl
    have hwordM : 64 * ((a.m : ℤ) * a.m + 1) ≤ lim.word := by
      have h := mul_le_word (x := 1) (y := a.m * a.m + 1) (z := 64) hword hone le_rfl (by omega)
      push_cast at h; linarith
    have hlam : Λ ≤ a.V + 2 := by
      rw [H.lam]; unfold Lam; rcases Nat.eq_zero_or_pos a.V with hV | hV
      · simp [hV]
      · have : Nat.log 2 (2 * a.V) = Nat.log 2 a.V + 1 := by rw [Nat.mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
        have := Nat.log_lt_self 2 (show a.V ≠ 0 by omega); omega
    have htr : ∀ {l}, l ≤ a.n → tResid l a.V ≤ tResid a.n a.V := fun hl => by unfold tResid; gcongr
    have htt : ∀ {l}, l ≤ a.n → tTally l ≤ tTally a.n := fun hl => by unfold tTally; omega
    have htc : ∀ {l}, l ≤ a.n → tColl l a.V ≤ tColl a.n a.V := fun hl => by
      have := htr hl; have := htt hl; unfold tColl; omega
    have hth : ∀ {l}, l ≤ a.n → tHeavy l a.V ≤ tHeavy a.n a.V := fun hl => by
      have := htr hl; have := htt hl; unfold tHeavy; omega
    have hmod_le : tModulus a.np a.X₁.len a.X₂.len a.X₃.len a.V ≤ tModulus a.np a.n a.n a.n a.V := by
      have hc1 := htc H.mem.set₁.le; have hc2 := htc H.mem.set₂.le; have hc3 := htc H.mem.set₃.le
      have : tSearch a.np a.X₁.len a.X₂.len a.X₃.len a.V ≤ tSearch a.np a.n a.n a.n a.V :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      unfold tModulus; omega
    have harr_le : tNodeArray a.m a.X₁.len a.X₂.len a.X₃.len a.V ≤ tNodeArray a.m a.n a.n a.n a.V := by
      have hl1 := H.mem.set₁.le; have hl2 := H.mem.set₂.le; have hl3 := H.mem.set₃.le
      have hr1 := htr hl1; have hr2 := htr hl2; have hr3 := htr hl3
      have ht1 := htt hl1; have ht2 := htt hl2; have ht3 := htt hl3
      unfold tNodeArray; omega
    have htime : 178 + tModulus a.np a.X₁.len a.X₂.len a.X₃.len a.V +
        tNodeArray a.m a.X₁.len a.X₂.len a.X₃.len a.V + T (8 * a.m ^ 2) (60 * a.V + 40) +
        tHeavy a.X₁.len a.V + tHeavy a.X₂.len a.V + tHeavy a.X₃.len a.V +
        tNodes T a.n a.V a.m a.np ((a.child₁ Mo).calls Λ f) +
        tNodes T a.n a.V a.m a.np ((a.child₂ Mo).calls Λ f) +
        tNodes T a.n a.V a.m a.np ((a.child₃ Mo).calls Λ f) ≤
        tNodes T a.n a.V a.m a.np (a.calls Λ (f + 1)) := by
      have hh1 := hth H.mem.set₁.le; have hh2 := hth H.mem.set₂.le; have hh3 := hth H.mem.set₃.le
      have hcalls : a.calls Λ (f + 1) =
          1 + ((a.child₁ Mo).calls Λ f + (a.child₂ Mo).calls Λ f + (a.child₃ Mo).calls Λ f) := by
        simp [NodeArgs.calls, treeCalls, if_neg hS, ← hMo]
      rw [hcalls]; generalize (a.child₁ Mo).calls Λ f = c₁, (a.child₂ Mo).calls Λ f = c₂, (a.child₃ Mo).calls Λ f = c₃
      simp only [tNodes]
      have hnd : tNode T a.n a.V a.m a.np = tModulus a.np a.n a.n a.n a.V + tNodeArray a.m a.n a.n a.n a.V +
          T (8 * a.m ^ 2) (60 * a.V + 40) + 3 * tHeavy a.n a.V + 300 := rfl
      rw [show (1 + (c₁ + c₂ + c₃)) * (tNode T a.n a.V a.m a.np + 60) = (tNode T a.n a.V a.m a.np + 60) +
        c₁ * (tNode T a.n a.V a.m a.np + 60) + c₂ * (tNode T a.n a.V a.m a.np + 60) +
        c₃ * (tNode T a.n a.V a.m a.np + 60) by ring]; omega
    have hyes : a.Yes Λ (f + 1) ↔ ConvOne (8 * a.m ^ 2) (Node.oneArray ⟨a.X₁.set, a.X₂.set, a.X₃.set, Mo⟩ a.V) ∨
        (a.child₁ Mo).Yes Λ f ∨ (a.child₂ Mo).Yes Λ f ∨ (a.child₃ Mo).Yes Λ f := by
      simp only [NodeArgs.Yes, TreeYes, NodeArgs.child₁, NodeArgs.child₂, NodeArgs.child₃, Slot.heavy,
        Env.push, nodes, if_neg hS, ← hMo, List.mem_cons, List.mem_append, or_and_right, exists_or,
        exists_eq_left, or_assoc]
    have hV : μ cx = a.V := by simpa using H.ctx 0 (by simp)
    have hm : μ (cx + 1) = a.m := by simpa using H.ctx 1 (by simp)
    have hΛc : μ (cx + 2) = Λ := by simpa using H.ctx 2 (by simp)
    have hnp : μ (cx + 3) = a.np := by simpa using H.ctx 3 (by simp)
    have hpr : μ (cx + 4) = a.pr := by simpa using H.ctx 4 (by simp)
    have hcnt : μ (cx + 5) = a.cnt := by simpa using H.ctx 5 (by simp)
    have haddr : ∀ j : ℤ, 0 ≤ j → ((cx : ℤ) + j).toNat = cx + j.toNat := fun _ _ => by omega
    have hbelow := H.belowCtx; have hnonneg : (0 : ℤ) ≤ (a.m : ℤ) * a.m := by positivity
    have hokM : (modulusNeed a.n a.V a.m).Ok lim a.fr (d + 1) := by
      refine H.ok.mono ?_ ?_ ?_ <;> simp only [nodesNeed] <;> omega
    have hokA : (nodeArrayNeed a.n a.V a.m).Ok lim (a.fr + 8 * a.m ^ 2) (d + 1) := by
      refine H.ok.mono ?_ ?_ ?_ <;> simp only [nodesNeed, nodeArrayNeed, modulusNeed] <;> omega
    have hokS : (r (8 * a.m ^ 2) (60 * a.V + 40)).Ok lim (a.fr + 8 * a.m ^ 2) (d + 1) := by
      refine H.ok.mono ?_ ?_ ?_ <;> simp only [nodesNeed] <;> omega
    refine Ends.mono ?_ (Nat.sub_le_sub_right htime 16) fun _ h => h
    light_set a.V using hV; light_set a.m using hm; light_set Λ using haddr, hΛc
    light_set a.np using haddr, hnp; light_set a.pr using haddr, hpr; light_set a.cnt using haddr, hcnt
    change Ends _ _ _ _ ⟨frame (nodesL f a Λ cx []), μ⟩ _ _
    light_call (C.modulus a Λ μ H.mem hlam (d + 1) hokM) with _ μ₁ ⟨rfl, kept₁⟩
    rw [← hMo]
    light_set (8 * a.m ^ 2 : ℕ) using hsq
    light_set (a.fr + 8 * a.m ^ 2 : ℕ) using hsq
    change Ends _ _ _ _ ⟨frame (nodesL f a Λ cx [Mo, (8 * a.m ^ 2 : ℕ), (a.fr + 8 * a.m ^ 2 : ℕ)]), μ₁⟩ _ _
    light_call (C.array (a.push (8 * a.m ^ 2)) Mo a.fr μ₁ ((H.mem.kept kept₁).push .refl) hM1 hM
      ⟨le_rfl, Or.inr H.mem.set₁.below, Or.inr H.mem.set₂.below, Or.inr H.mem.set₃.below,
        Or.inr H.mem.envOk.belowCnt⟩ (d + 1) hokA) with rA μ₂ ⟨harr, (kept₂ : KeptBut μ₁ μ₂ (a.fr + 8 * a.m ^ 2) a.fr (8 * a.m ^ 2))⟩
    have hc3 : Meets lim (P₀ ++ R) pC3 (d + 1) [(8 * a.m ^ 2 : ℕ), (60 * a.V + 40 : ℕ), a.fr, (a.fr + 8 * a.m ^ 2 : ℕ)] μ₂
        (T (8 * a.m ^ 2) (60 * a.V + 40)) fun res μ' =>
          res = flag (ConvOne (8 * a.m ^ 2) (Node.oneArray ⟨a.X₁.set, a.X₂.set, a.X₃.set, Mo⟩ a.V)) ∧
            Kept μ₂ μ' (a.fr + 8 * a.m ^ 2) := by
      have hm1 : 1 ≤ a.m ^ 2 := Nat.one_le_pow _ _ H.m_pos
      refine (C.solver.meets R (⟨8 * a.m ^ 2, 60 * a.V + 40, a.fr,
        (List.range (8 * a.m ^ 2)).map fun u => Node.oneArray ⟨a.X₁.set, a.X₂.set, a.X₃.set, Mo⟩ a.V u⟩ : VecInst)
        (a.fr + 8 * a.m ^ 2) ⟨show 1 ≤ 8 * a.m ^ 2 by omega, show 1 ≤ 60 * a.V + 40 by omega, by simp,
          fun u hu => by simp [harr u (by simpa using hu)], fun e he => by
            obtain ⟨u, -, rfl⟩ := List.mem_map.1 he
            exact_mod_cast Node.abs_oneArray_le (ν := ⟨a.X₁.set, a.X₂.set, a.X₃.set, Mo⟩) H.mem.set₁.bdd H.mem.set₂.bdd H.mem.set₃.bdd u,
          le_rfl⟩ hokS).mono le_rfl ?_
      rintro _ _ ⟨rfl, kept⟩; refine ⟨flag_congr ?_, kept⟩
      have hvec : vecOf (8 * a.m ^ 2) ((List.range (8 * a.m ^ 2)).map fun u => Node.oneArray ⟨a.X₁.set, a.X₂.set, a.X₃.set, Mo⟩ a.V u) =
          fun i : Fin (8 * a.m ^ 2) => Node.oneArray ⟨a.X₁.set, a.X₂.set, a.X₃.set, Mo⟩ a.V i := by
        funext i; unfold vecOf; rw [List.getD_eq_getElem _ _ (by simp)]; simp
      rw [hvec]; exact convolution3SUM_iff_convOne _ _
    light_call hc3 with r₀ μ₃ ⟨hr₀, kept₃⟩
    change Ends _ _ _ _ ⟨frame (nodesL f a Λ cx [Mo, (8 * a.m ^ 2 : ℕ), (a.fr + 8 * a.m ^ 2 : ℕ), rA, r₀]), μ₃⟩ _ _
    exact (nodesTail_ends C.heavy ih H ((kept₁.then kept₂ fun b hb => by omega).then kept₃ fun b hb => by omega)
      hn hM1 hM hr₀ hyes).mono (by light_time) fun _ h => h

end Light.Sec3.ChanHe
