module

public import ThreeSumApsp.Programs.Sec4.Theorem30.NineFirst
public import ThreeSumApsp.Spec.Sec4.Theorem30.NineScan

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def markStmt : Stmt := .set 5 (k 1) ;; .set 6 (v 4) ;; .set 7 (v 8)

def raiseTest : Stmt :=
  .ite (v 9 <' k 8) markStmt (.ite (v 9 =' k 8) (.ite (v 8 <' v 3) markStmt .skip) .skip)

def scanRound : Stmt :=
  .set 9 (M (v 0 +' v 4)) ;; raiseTest ;; .ite (v 9 =' k 9) (.set 8 (v 8 +' k 1)) .skip ;; .set 4 (v 4 +' k 1)

def needStmt : Stmt :=
  .set 9 (M (v 0 +' v 6)) ;; .set 10 (v 2 -' v 7) ;;
  .ite (v 9 =' k 8) (.set 10 (v 10 -' k 1)) .skip ;; .ite (v 10 <' k 0) (.set 10 (k 0)) .skip

def raiseStmt : Stmt :=
  needStmt ;; .store (v 0 +' v 6) (v 9 +' k 1) ;; .set 4 (v 6 +' k 1) ;; fillTail ;; .set 0 (k 1)

def nineNextBody : Stmt :=
  .set 4 (k 0) ;; .while (v 4 <' v 1) scanRound ;; .ite (v 5 =' k 1) raiseStmt (.set 0 (k 0))

private abbrev scanFrame (a n lo hi i : ℕ) (s : NineScan) (dg : ℕ) : ℕ → ℤ :=
  frame [a, n, lo, hi, i, s.found, s.pos, s.before, s.nines, dg]

theorem nineNext_spec (hP : P[Proc.nineNext]? = some nineNextBody) (hs : Std lim) : NineNextSpec lim P := by
  rintro a _ lo hi l μ hseg hmem ha d _
  obtain ⟨rfl, -, hlo, -⟩ := (mem_nineStrs l).1 hmem
  refine ⟨nineNextBody, hP, ?_⟩
  light_facts hs; unfold tNineNext
  light_set (0 : ℕ)
  refine Ends.next _ (Ends.whileBlock (fun i σ => ∃ dg : ℕ, σ = ⟨scanFrame a l.length lo hi i (nineScan hi l i) dg, μ⟩)
    l.length ⟨0, congrArg (State.mk · μ) (frame_append_zeros _ 5).symm⟩
    (fun i _ hi' ⟨dg', hσ⟩ => by
      subst hσ
      have hnines : (nineScan hi l i).nines ≤ i := by
        rw [(nineScan_inv hi l hi'.le).nines]; exact List.count_le_length.trans (List.length_take_le _ _)
      have hcell := hseg.read hi'
      refine ⟨by simp, by simp [scanFrame]; omega, (show scanRound.Runs lim ⟨scanFrame a l.length lo hi i (nineScan hi l i) dg', μ⟩
          (· = ⟨scanFrame a l.length lo hi (i + 1) (nineScanStep hi i (l.getD i 0) (nineScan hi l i)) (l.getD i 0), μ⟩) by
        generalize l.getD i 0 = dg at hcell ⊢; generalize nineScan hi l i = s at hnines ⊢
        have h8 : ((dg : ℤ) = 8) = (dg = 8) := by norm_cast
        have h9 : ((dg : ℤ) = 9) = (dg = 9) := by norm_cast
        simp only [scanRound, raiseTest, markStmt, scanFrame, nineScanStep, canRaise]
        rcases (by omega : (dg < 8 ∧ dg ≠ 8 ∧ dg ≠ 9) ∨ (dg = 8 ∧ s.nines < hi) ∨ (dg = 8 ∧ ¬ s.nines < hi) ∨
          dg = 9 ∨ (¬ dg < 8 ∧ dg ≠ 8 ∧ dg ≠ 9)) with ⟨_, _, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl | ⟨_, _, _⟩ <;>
          constructor <;> simp [Limits.Addr, abs_le, update_frame_setLocal, *] <;> omega).mono
        fun _ hσ' => ⟨l.getD i 0, by rw [hσ', nineScan_succ hi l hi']⟩⟩)
    (fun _ ⟨dg', hσ⟩ => ?_) (hT := le_rfl)) (by simp [scanRound, raiseTest, markStmt]; omega)
  subst hσ; refine ⟨by simp, by simp [scanFrame], ?_⟩
  have hsc : scanRound.blockCost = 35 := rfl; rw [hsc]
  rw [nineNext_eq_scan]
  refine Ends.iteLast (fun hfound => ?_) (fun hfound => ?_) (by light_side)
  · have hfound' : (nineScan hi l l.length).found = 1 := by simpa [scanFrame] using hfound
    simp only [if_pos hfound', Option.getD_some, Option.isSome_some, if_true]
    have hinv := nineScan_inv hi l le_rfl
    generalize nineScan hi l l.length = s at hinv hfound' ⊢
    have hp := hinv.pos_lt hfound'; have hdigit_le := le_of_canRaise (hinv.canRaise hfound')
    have hfits := raise_fits hp hdigit_le hlo; rw [← hinv.before hfound'] at hfits
    have hbefore : s.before ≤ l.length := by rw [hinv.before hfound']; exact List.count_le_length.trans (List.length_take_le' _ _)
    have hlon : lo ≤ l.length := hlo.trans List.count_le_length
    obtain ⟨dg, hdg⟩ : ∃ dg, l.getD s.pos 0 = dg := ⟨_, rfl⟩
    obtain ⟨need, hneed⟩ : ∃ need, lo - s.before - (if dg = 8 then 1 else 0) = need := ⟨_, rfl⟩
    have hneed_le : need ≤ lo - s.before := hneed ▸ Nat.sub_le _ _
    rw [hdg] at hdigit_le
    refine Ends.next 23 (Ends.block ((show needStmt.Runs lim ⟨scanFrame a l.length lo hi l.length s dg', μ⟩
        (· = ⟨frame [a, l.length, lo, hi, l.length, s.found, s.pos, s.before, s.nines, dg,
          ((lo - s.before - (if dg = 8 then 1 else 0) : ℕ) : ℤ)], μ⟩) by
      have hcell : μ (a + s.pos) = dg := hdg ▸ hseg.read hp
      have h8 : ((dg : ℤ) = 8) = (dg = 8) := by norm_cast
      have hz1 : (lo : ℤ) - s.before - 1 < 0 → lo - s.before - 1 = 0 := by omega
      have hc1 : ¬ (lo : ℤ) - s.before - 1 < 0 → ((lo - s.before - 1 : ℕ) : ℤ) = (lo : ℤ) - s.before - 1 := by omega
      have hz0 : (lo : ℤ) - s.before < 0 → lo - s.before = 0 := by omega
      have hc0 : ¬ (lo : ℤ) - s.before < 0 → ((lo - s.before : ℕ) : ℤ) = (lo : ℤ) - s.before := by omega
      simp only [needStmt, scanFrame]
      rcases (by omega : (dg = 8 ∧ (lo : ℤ) - s.before - 1 < 0) ∨ (dg = 8 ∧ ¬ (lo : ℤ) - s.before - 1 < 0) ∨
        (dg ≠ 8 ∧ (lo : ℤ) - s.before < 0) ∨ (dg ≠ 8 ∧ ¬ (lo : ℤ) - s.before < 0)) with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        constructor <;> simp [Limits.Addr, abs_le, update_frame_setLocal, *] <;> omega).mono ?_) (by rfl)) (by simp; omega)
    rintro _ rfl; rw [hneed]
    light_store (a + s.pos) (dg + 1 : ℕ); light_set (s.pos + 1 : ℕ)
    light_piece (fillTail_spec hs (i₀ := s.pos + 1) (need := need) ha (by omega) _ rfl rfl rfl rfl) with ⟨_, μ'⟩ ⟨rfl, htail, hsame⟩
    refine Ends.setLast ⟨?_, by simp, (SameOutside.refl.update ⟨by omega, by omega⟩ _).trans (hsame.mono (by omega) (by omega))⟩
    have hlen : a + (List.map (fun x : ℕ => (x : ℤ)) (l.take s.pos)).length = a + s.pos := by
      rw [List.length_map, List.length_take, min_eq_left hp.le]
    rw [raiseAt, SegN, List.map_append, seg_append, List.map_cons, seg_cons, hlen, Nat.sub_sub, List.map_take, hdg, hneed]
    exact ⟨(hseg.take s.pos).congr fun _ hi => by rw [hsame _ (Or.inl (by simp at hi; omega)), Function.update_of_ne (by simp at hi; omega)],
      by rw [hsame _ (Or.inl (by omega)), Function.update_self], htail⟩
  · have hfound' : ¬ (nineScan hi l l.length).found = 1 := by simpa [scanFrame] using hfound
    simp only [if_neg hfound', Option.getD_none, Option.isSome_none]
    exact Ends.setLast ⟨hseg, by simp, SameOutside.refl⟩

end Light.Sec4
