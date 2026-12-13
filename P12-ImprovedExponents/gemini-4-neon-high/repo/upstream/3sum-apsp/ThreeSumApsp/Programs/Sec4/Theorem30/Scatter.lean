module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec4.Theorem30.Contracts

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

private def scDigit (x y run : ℕ) : ℕ := if x = 9 then (if y = 9 then (if run = 1 then 10 else 9) else y) else x
private def scRun (x y run : ℕ) : ℕ := if x = 9 ∧ y ≠ 9 then 0 else run
private def scPtr (x o : ℕ) : ℕ := if x = 9 then o + 1 else o

def scatterRound : Stmt :=
  .set 7 (M (v 0 +' v 5)) ;;
  .ite (v 7 =' k 9)
    (.set 7 (M (v 1 +' v 6)) ;; .set 6 (v 6 +' k 1) ;;
     .ite (v 7 =' k 9) (.ite (v 4 =' k 1) (.set 7 (k 10)) .skip) (.set 4 (k 0))) .skip ;;
  .store (v 2 +' v 5) (v 7) ;; .set 5 (v 5 +' k 1)

def scatterBody : Stmt := .while (v 5 <' v 3) scatterRound

theorem scatter_spec {lim : Limits} {P : Program} (hP : P[Proc.scatter]? = some scatterBody)
    (hs : Std lim) : ScatterSpec lim P := by
  rintro w s out _ star wl sl μ hfirst hsecond rfl hsl hapartW hapartS hw_in hs_in hout_in d _
  refine ⟨scatterBody, hP, ?_⟩
  light_facts hs; unfold tScatter
  refine Ends.whileBlock (fun i σ => ∃ (μ' : ℕ → ℤ) (run o dg : ℕ) (done : List ℕ),
      σ = ⟨frame [w, s, out, wl.length, run, i, o, dg], μ'⟩ ∧ done.length = i ∧ o = (wl.take i).count 9 ∧
      done ++ scatter (wl.drop i) (starRunIf (decide (run = 1)) (sl.drop o)) = scatter wl (starRunIf star sl) ∧
      SegN μ' out done ∧ SameOutside μ μ' out wl.length) wl.length
    ⟨μ, if star then 1 else 0, 0, 0, [], congrArg (State.mk · μ) ((frame_append_zeros _ 3).symm.trans (by cases star <;> rfl)),
      rfl, rfl, by cases star <;> rfl, Seg.nil, .refl⟩
    (fun i _ hi ⟨μ', run, o, dg, done, hσ, hlen, hptr, hrest, hdone, hsame⟩ => ?_)
    (fun _ ⟨_, _, _, _, done, hσ, _, _, hrest, hdone, hsame⟩ => by
      subst hσ; rw [List.drop_length, scatter, List.append_nil] at hrest
      exact ⟨by simp, by simp, hrest ▸ hdone, hsame⟩)
    (by simp [scatterRound]; omega)
  subst hσ
  have hptr_lt : wl.getD i 0 = 9 → o < sl.length := fun h9 => by
    have hle : (wl.take (i + 1)).count 9 ≤ wl.count 9 := (List.take_sublist _ _).count_le _
    rw [List.count_take_succ_getD wl 9 hi 0, if_pos h9, ← hptr] at hle; omega
  have hx : μ' (w + i) = (wl.getD i 0 : ℕ) := (hsame _ (by omega)).trans (hfirst.read hi)
  have hy : wl.getD i 0 = 9 → μ' (s + o) = (sl.getD o 0 : ℕ) ∧ s + o + 1 < lim.space := fun h9 =>
    have := hptr_lt h9; ⟨(hsame _ (by omega)).trans (hsecond.read this), by omega⟩
  have hrun : scatterRound.Runs lim ⟨frame [w, s, out, wl.length, run, i, o, dg], μ'⟩
      (· = ⟨frame [w, s, out, wl.length, scRun (wl.getD i 0) (sl.getD o 0) run, (i + 1 : ℕ),
        scPtr (wl.getD i 0) o, scDigit (wl.getD i 0) (sl.getD o 0) run],
        Function.update μ' (out + i) (scDigit (wl.getD i 0) (sl.getD o 0) run)⟩) := by
    generalize wl.getD i 0 = x at hx hy ⊢; generalize sl.getD o 0 = y at hy ⊢
    have hcx : ((x : ℤ) = 9) = (x = 9) := by norm_cast
    have hcy : ((y : ℤ) = 9) = (y = 9) := by norm_cast
    have hcr : ((run : ℤ) = 1) = (run = 1) := by norm_cast
    have haddr : ((out : ℤ) + i).toNat = out + i := by omega
    simp only [scatterRound, scDigit, scRun, scPtr]
    by_cases h9 : x = 9
    · obtain ⟨hcell, hpt⟩ := hy h9
      by_cases hy9 : y = 9 <;> by_cases hr : run = 1 <;> constructor <;>
        simp [Limits.Addr, abs_le, update_frame_setLocal, h9, hy9, hr, hcell, hx, hcx, hcy, hcr, haddr] <;> omega
    · constructor <;> simp [Limits.Addr, abs_le, update_frame_setLocal, h9, hx, hcx, hcy, hcr, haddr]; omega
  refine ⟨by simp, by simp; omega, hrun.mono fun σ' hσ' => ⟨_, _, _, _, done ++ [scDigit (wl.getD i 0) (sl.getD o 0) run],
    hσ', by rw [List.length_append, hlen, List.length_singleton],
    by rw [List.count_take_succ_getD wl 9 hi 0, ← hptr, scPtr]; split_ifs <;> rfl, ?_,
    by have := hdone.snoc (scDigit (wl.getD i 0) (sl.getD o 0) run); rwa [hlen] at this, hsame.update ⟨by omega, by omega⟩ _⟩⟩
  rw [List.append_assoc, List.singleton_append, ← hrest]; congr 1
  rw [List.drop_eq_getElem_cons hi, ← List.getD_eq_getElem wl 0 hi]
  generalize wl.getD i 0 = x at hptr_lt ⊢
  by_cases hx9 : x = 9
  · rw [List.drop_eq_getElem_cons (hptr_lt hx9), ← List.getD_eq_getElem sl 0 (hptr_lt hx9), hx9]
    generalize sl.getD o 0 = y
    by_cases hy9 : y = 9
    · rw [hy9, starRunIf_nine_cons, scatter_nine_cons]; by_cases hr : run = 1 <;> simp [scDigit, scRun, scPtr, hr]
    · rw [starRunIf_cons_of_ne hy9, scatter_nine_cons]; simp [scDigit, scRun, scPtr, hy9]
  · rw [scatter_cons_of_ne hx9]; simp [scDigit, scRun, scPtr, hx9]

end Light.Sec4
