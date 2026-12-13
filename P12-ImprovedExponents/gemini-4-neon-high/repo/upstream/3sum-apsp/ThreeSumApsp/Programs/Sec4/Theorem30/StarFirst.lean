module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec4.Theorem30.Contracts

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

private theorem lastStar_concat (l : List ℕ) (x : ℕ) :
    lastStar (l ++ [x]) = if x = 10 then some l.length else lastStar l := by
  induction l with
  | nil => simp [lastStar]
  | cons _ _ ih => rw [List.cons_append, lastStar, ih, lastStar]; by_cases hx : x = 10 <;> simp [hx]

def starFirstRound : Stmt :=
  .set 6 (M (v 0 +' v 4)) ;;
  .ite (v 6 =' k 9) (.ite (v 7 <' v 3) (.set 6 (k 10) ;; .set 7 (v 7 +' k 1)) .skip) .skip ;;
  .ite (v 6 =' k 10) (.set 5 (v 4)) .skip ;; .store (v 1 +' v 4) (v 6) ;; .set 4 (v 4 +' k 1)

def starFirstBody : Stmt := .while (v 4 <' v 2) starFirstRound ;; .set 0 (v 5)

theorem starFirst_spec {lim : Limits} {P : Program} (hP : P[Proc.starFirst]? = some starFirstBody)
    (hs : Std lim) : StarFirstSpec lim P := by
  rintro cur box _ e l μ hseg rfl hapart hcur hbox d _
  refine ⟨starFirstBody, hP, ?_⟩
  light_facts hs; have hlen : (starFirst e l).length = l.length := length_starFirst e l
  let turned : ℕ → ℕ := fun i => min e ((l.take i).count 9)
  let lastPos : ℕ → ℕ := fun i => (lastStar ((starFirst e l).take i)).getD 0
  unfold tStarFirst
  refine Ends.next _ (Ends.whileBlock (fun i σ => ∃ (μ' : ℕ → ℤ) (dg : ℕ),
      σ = ⟨frame [cur, box, l.length, e, i, lastPos i, dg, turned i], μ'⟩ ∧
      SegN μ' box ((starFirst e l).take i) ∧ SameOutside μ μ' box l.length) l.length
    ⟨μ, 0, by simp only [turned, lastPos, List.take_zero, List.count_nil, Nat.min_zero, starFirst, lastStar, Option.getD_none]; exact congrArg (State.mk · μ) (frame_append_zeros _ 4).symm, Seg.nil, .refl⟩
    (fun i _ hi ⟨μ', dg, hσ, hcopy, hsame⟩ => ?_)
    (fun _ ⟨μ', dg, hσ, hcopy, hsame⟩ => by
      subst hσ; rw [← hlen, List.take_length] at hcopy
      refine ⟨by simp, by simp, ?_⟩
      have hrc : starFirstRound.blockCost = 34 := rfl; rw [hrc]
      light_set (lastPos l.length)
      exact ⟨hcopy, by simp [lastPos, ← hlen], hsame⟩) (hT := le_rfl)) (by simp [starFirstRound]; omega)
  subst hσ
  have hcell : μ' (cur + i) = (l.getD i 0 : ℕ) := (hsame _ (by omega)).trans (hseg.read hi)
  have hturned : turned i ≤ i := (min_le_right _ _).trans (List.count_le_length.trans (List.length_take_le _ _))
  have hrun : starFirstRound.Runs lim ⟨frame [cur, box, l.length, e, i, lastPos i, dg, turned i], μ'⟩
      (· = ⟨frame [cur, box, l.length, e, (i + 1 : ℕ),
        ((if (if l.getD i 0 = 9 ∧ turned i < e then 10 else l.getD i 0) = 10 then i else lastPos i : ℕ) : ℤ),
        ((if l.getD i 0 = 9 ∧ turned i < e then 10 else l.getD i 0 : ℕ) : ℤ),
        ((if l.getD i 0 = 9 ∧ turned i < e then turned i + 1 else turned i : ℕ) : ℤ)],
        Function.update μ' (box + i) ((if l.getD i 0 = 9 ∧ turned i < e then 10 else l.getD i 0 : ℕ) : ℤ)⟩) := by
    generalize l.getD i 0 = x at hcell ⊢; generalize turned i = c at hturned ⊢; generalize lastPos i = p
    have h9 : ((x : ℤ) = 9) = (x = 9) := by norm_cast
    have h10 : ((x : ℤ) = 10) = (x = 10) := by norm_cast
    have haddr : ((box : ℤ) + i).toNat = box + i := by omega
    simp only [starFirstRound]
    by_cases h9' : x = 9 <;> by_cases hlt : c < e <;> by_cases h10' : x = 10 <;> constructor <;>
      simp [Limits.Addr, abs_le, update_frame_setLocal, *] <;> omega
  refine ⟨by simp, by simp; omega, hrun.mono fun σ' hσ' => ?_⟩
  have hgD : (starFirst e l).getD i 0 = if l.getD i 0 = 9 ∧ turned i < e then 10 else l.getD i 0 := by rw [getD_starFirst]; simp [turned]
  have hts : turned (i + 1) = if l.getD i 0 = 9 ∧ turned i < e then turned i + 1 else turned i := by
    simp only [turned, List.count_take_succ_getD l 9 hi 0]; split_ifs <;> omega
  have hlp : lastPos (i + 1) = if (starFirst e l).getD i 0 = 10 then i else lastPos i := by
    have hi' : i < (starFirst e l).length := by rwa [hlen]
    simp only [lastPos]; rw [List.take_succ_getD _ hi' 0, lastStar_concat, List.length_take, Nat.min_eq_left hi'.le]; split_ifs <;> rfl
  rw [← hgD, ← hts, ← hlp] at hσ'
  refine ⟨_, _, hσ', ?_, hsame.update ⟨by omega, by omega⟩ _⟩
  have hsnoc := hcopy.snoc ((starFirst e l).getD i 0)
  rwa [List.length_take, hlen, Nat.min_eq_left hi.le, ← List.take_succ_getD _ (hlen ▸ hi) 0] at hsnoc

end Light.Sec4
