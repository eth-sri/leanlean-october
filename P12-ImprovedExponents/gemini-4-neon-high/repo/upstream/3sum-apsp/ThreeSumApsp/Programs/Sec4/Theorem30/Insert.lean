module

public import ThreeSumApsp.Lang.Lib.Pass
public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec4.Theorem30.Contracts

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def clearLoop (x y : ℕ) : Stmt := .while (v x <' v y) (.store (v x) (k 0) ;; .set x (v x +' k 1))

private theorem clearLoop_spec (hs : Std lim) {x y a n T : ℕ} {loc μ : ℕ → ℤ} {Q : State → Prop}
    (hxy : y ≠ x) (hx : loc x = a) (hy : loc y = (a + n : ℕ)) (ha : a + n < lim.space)
    (done : Q ⟨Function.update loc x ((a + n : ℕ) : ℤ), wrote μ a (fun _ => 0) n⟩)
    (hT : n * 11 + 4 ≤ T := by light_time) : Ends lim P d (clearLoop x y) ⟨loc, μ⟩ T Q := by
  light_facts hs
  exact Ends.whileBlock (fun j σ => σ = ⟨Function.update loc x ((a + j : ℕ) : ℤ), wrote μ a (fun _ => 0) j⟩) n
    (by rw [wrote_zero, Nat.add_zero, ← hx, Function.update_eq_self])
    (fun j _ hj hσ => by subst hσ; have haddr : ((a : ℤ) + j).toNat = a + j := by omega
                         exact ⟨by simp, by simp [hxy, hy]; omega, by light_side, by rw [← wrote_succ]; simp [haddr, add_assoc]⟩)
    (fun _ hσ => by subst hσ; exact ⟨by simp, by simp [hxy, hy], done⟩) hT

private theorem trieMem_new {μ : ℕ → ℤ} {tr cap fp : ℕ} {T : List ℤ} (h : TrieMem μ tr cap fp T) (hcap : T.length + 11 ≤ cap) :
    TrieMem (Function.update (wrote μ (tr + T.length) (fun _ => 0) 11) fp ((T.length + 11 : ℕ) : ℤ)) tr cap fp (trieNew T) ∧
      SameOutsideTrie μ (Function.update (wrote μ (tr + T.length) (fun _ => 0) 11) fp ((T.length + 11 : ℕ) : ℤ)) tr cap fp := by
  have hfp := h.fp_out
  have hsame : SameOutside μ (wrote μ (tr + T.length) (fun _ => 0) 11) (tr + T.length) 11 := sameOutside_wrote le_rfl
  exact ⟨⟨Seg.update_out (seg_append.2 ⟨h.seg.keep, fun i hi => by rw [wrote_done (by simpa using hi), List.getElem_replicate]⟩)
      (by rw [List.length_append, List.length_replicate]; omega) _,
      by rw [Function.update_self, length_trieNew], by rwa [length_trieNew], hfp⟩,
    fun b ⟨hb, hbfp⟩ => by rw [Function.update_of_ne hbfp]; exact hsame b (by omega)⟩

private theorem trieMem_set {μ : ℕ → ℤ} {tr cap fp q : ℕ} {T : List ℤ} (h : TrieMem μ tr cap fp T) (hq : q < T.length) (x : ℤ) :
    TrieMem (Function.update μ (tr + q) x) tr cap fp (T.set q x) ∧ SameOutsideTrie μ (Function.update μ (tr + q) x) tr cap fp := by
  have hfp := h.fp_out; have hcap := h.le_cap
  exact ⟨⟨h.seg.update_in hq x, by rw [Function.update_of_ne (by omega), h.free, List.length_set], by simpa using hcap, hfp⟩,
    fun _ hb => Function.update_of_ne (by omega) _ _⟩

def newRootBody : Stmt :=
  .set 2 (M (v 1)) ;; .set 3 (v 0 +' v 2) ;; .set 4 (v 3 +' k 11) ;;
  clearLoop 3 4 ;; .store (v 1) (v 2 +' k 11) ;; .set 0 (v 2)

theorem newRoot_spec (hP : P[Proc.newRoot]? = some newRootBody) (hs : Std lim) : NewRootSpec lim P := by
  intro tr cap fp T μ hT hcap htr hfp d _
  refine ⟨newRootBody, hP, ?_⟩
  have hfree := hT.free; light_facts hs; unfold tNewRoot
  light_set T.length using hfree; light_set (tr + T.length : ℕ); light_set (tr + T.length + 11 : ℕ)
  refine Ends.next _ (clearLoop_spec hs (a := tr + T.length) (n := 11) (by decide) rfl rfl (by omega) ?_ (hT := le_rfl))
  rw [update_frame_setLocal]; light_store fp (T.length + 11 : ℕ); light_set T.length
  exact ⟨rfl, trieMem_new hT hcap⟩

def allocStmt : Stmt :=
  .set 8 (M (v 5)) ;; .store (v 7) (v 8) ;; .set 9 (v 0 +' v 8) ;; .set 10 (v 9 +' k 11) ;;
  clearLoop 9 10 ;; .store (v 5) (v 8 +' k 11)

def insertRound : Stmt :=
  .set 7 (v 0 +' v 1 +' M (v 2 +' v 6)) ;; .ite (M (v 7) =' k 0) allocStmt .skip ;; .set 1 (M (v 7))

def insertBody : Stmt := Stmt.for 6 (v 3) insertRound ;; .store (v 0 +' v 1) (v 4)

private def insChild (T : List ℤ) (q : ℕ) : List ℤ := if T.getD q 0 = 0 then trieNew (T.set q T.length) else T

private structure InsProg (T : List ℤ) (root : ℕ) (kl : List ℕ) (val : ℤ) (i : ℕ) (Ti : List ℤ) (p : ℕ) : Prop where
  ok : InsertOK Ti p (kl.drop i)
  eq : trieInsert T root kl val = trieInsert Ti p (kl.drop i) val
  len : Ti.length ≤ T.length + 11 * i

private theorem InsProg.inside {T Ti : List ℤ} {root i p : ℕ} {kl : List ℕ} {val : ℤ} (h : InsProg T root kl val i Ti p) :
    p + 11 ≤ Ti.length := by
  have hok := h.ok; generalize kl.drop i = rest at hok; cases rest with | nil => exact hok.2 | cons _ _ => exact hok.2.1

private def InsInv (x : InsertArgs) (μ : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (Ti : List ℤ) (p : ℕ) (x₇ x₈ x₉ x₁₀ : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.tr, p, x.key, x.kl.length, x.val, x.fp, i, x₇, x₈, x₉, x₁₀], μ'⟩ ∧
    InsProg x.T x.root x.kl x.val i Ti p ∧ TrieMem μ' x.tr x.cap x.fp Ti ∧ SameOutsideTrie μ μ' x.tr x.cap x.fp

theorem insert_spec (hP : P[Proc.insert]? = some insertBody) (hs : Std lim) : InsertSpec lim P := by
  intro x μ pre d _
  refine .of_body hP ?_
  rw [InsertArgs.vals, ← pre.len]; light_facts hs pre; unfold tInsert
  refine Ends.next _ (Ends.for (InsInv x μ) x.kl.length 161
    ⟨x.T, x.root, 0, 0, 0, 0, μ, by rw [update_frame_setLocal, ← frame_append_zeros _ 4]; rfl, ⟨pre.walk, rfl, by omega⟩, pre.trie, .refl⟩
    (fun i _ hi _ ⟨Ti, p, x₇, x₈, x₉, x₁₀, μ', hσ, hprog, hmem, hsame⟩ => ?_)
    (fun _ _ ⟨Ti, p, _, _, _, _, μ', hσ, hprog, hmem, hsame⟩ => ?_)
    (fun _ _ _ _ ⟨_, _, _, _, _, _, _, hσ, _⟩ => by subst hσ; simp) (hT := le_rfl)) (by have := pre.len; simp; omega)
  · subst hσ; have hroom := pre.room; have harea := pre.area_in; have hin := hprog.inside
    light_facts hmem hprog
    have hsym : x.kl[i] < 11 := pre.digits _ (List.getElem_mem hi)
    have hstep : 0 < (insChild Ti (p + x.kl[i])).getD (p + x.kl[i]) 0 ∧
        InsProg x.T x.root x.kl x.val (i + 1) (insChild Ti (p + x.kl[i])) ((insChild Ti (p + x.kl[i])).getD (p + x.kl[i]) 0).toNat := by
      have hok := hprog.ok; have heq := hprog.eq; rw [List.drop_eq_getElem_cons hi] at hok heq; rw [trieInsert] at heq
      obtain ⟨hpos, -, hbranch⟩ := hok; unfold insChild
      by_cases hz : Ti.getD (p + x.kl[i]) 0 = 0
      · rw [if_pos hz] at hbranch heq ⊢
        have hg : (trieNew (Ti.set (p + x.kl[i]) Ti.length)).getD (p + x.kl[i]) 0 = Ti.length := by
          rw [trieNew, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), List.getElem?_set_self (by omega)]; rfl
        rw [hg, Int.toNat_natCast]; exact ⟨by omega, hbranch, heq, by rw [length_trieNew, List.length_set]; omega⟩
      · rw [if_neg hz] at hbranch heq ⊢; exact ⟨hbranch.1, hbranch.2, heq, by omega⟩
    obtain ⟨hchild, hnext⟩ := hstep
    have hcell : μ' (x.key + i) = (x.kl[i] : ℕ) := (hsame _ ⟨by omega, by omega⟩).trans (pre.seg.getElem hi)
    have hq : p + x.kl[i] < Ti.length := by omega
    light_set (x.tr + (p + x.kl[i]) : ℕ) using hcell
    generalize p + x.kl[i] = q at hchild hnext hq ⊢
    have hptr : μ' (x.tr + q) = Ti.getD q 0 := hmem.seg.getD hq 0
    have hdown : ∀ {μ₂} {y₈ y₉ y₁₀ : ℤ} {t : ℕ}, 3 ≤ t → TrieMem μ₂ x.tr x.cap x.fp (insChild Ti q) →
        SameOutsideTrie μ μ₂ x.tr x.cap x.fp →
        Ends lim P d (.set 1 (M (v 7))) ⟨frame [x.tr, p, x.key, x.kl.length, x.val, x.fp, i, (x.tr + q : ℕ), y₈, y₉, y₁₀], μ₂⟩ t
          fun σ' => σ'.loc 6 = i ∧ InsInv x μ (i + 1) { σ' with loc := Function.update σ'.loc 6 ((i : ℤ) + 1) } := fun ht hm hs₂ => by
      light_facts hm
      have hq' : q < (insChild Ti q).length := by
        unfold insChild; split_ifs
        · rw [length_trieNew, List.length_set]; omega
        · exact hq
      have hread := hm.seg.getD hq' 0
      generalize (insChild Ti q).getD q 0 = c at hchild hnext hread
      light_set (c.toNat : ℕ) using hread
      exact ⟨rfl, _, _, _, _, _, _, _, by rw [update_frame_setLocal]; rfl, hnext, hm, hs₂⟩
    refine Ends.iteThen (fun hz => ?_) (fun hz => ?_) (by light_side)
    · have hz' : Ti.getD q 0 = 0 := by rw [← hptr]; simpa using hz
      have hfree := hmem.free; obtain ⟨hset, hsame1⟩ := trieMem_set hmem hq (Ti.length : ℤ)
      have hnew := trieMem_new hset (by rw [List.length_set]; omega); rw [List.length_set] at hnew
      refine Ends.next 144 ?_
      light_set Ti.length using hfree; light_store (x.tr + q) Ti.length
      light_set (x.tr + Ti.length : ℕ); light_set (x.tr + Ti.length + 11 : ℕ)
      refine Ends.next _ (clearLoop_spec hs (a := x.tr + Ti.length) (n := 11) (by decide) rfl rfl (by omega) ?_ (hT := le_rfl))
      rw [update_frame_setLocal]; light_store x.fp (Ti.length + 11 : ℕ)
      exact hdown (by light_time) (by rw [insChild, if_pos hz']; exact hnew.1) (hsame.trans (hsame1.trans hnew.2))
    · have hz' : Ti.getD q 0 ≠ 0 := by rw [← hptr]; simpa using hz
      exact Ends.next 0 (Ends.skip (hdown (by light_time) (by rw [insChild, if_neg hz']; exact hmem) hsame))
  · subst hσ; have hin := hprog.inside; have hle := hmem.le_cap
    obtain ⟨hset, hsame'⟩ := trieMem_set hmem (q := p) (by omega) x.val
    have heq := hprog.eq; rw [List.drop_length, trieInsert] at heq
    light_store (x.tr + p) x.val; exact ⟨heq ▸ hset, hsame.trans hsame'⟩

end Light.Sec4
