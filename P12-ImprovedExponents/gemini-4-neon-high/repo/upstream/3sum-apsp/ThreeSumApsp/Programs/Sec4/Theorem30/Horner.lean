module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec4.Theorem30.Contracts

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

def hornerBody : Stmt :=
  .set 2 (k 0) ;; .set 3 (k 0) ;;
  .while (v 2 <' v 1) (.set 3 (v 3 *' k 10 +' M (v 0 +' v 2)) ;; .set 2 (v 2 +' k 1)) ;; .set 0 (v 3)

theorem horner_spec {lim : Limits} {P : Program} (hP : P[Proc.horner]? = some hornerBody) (hs : Std lim) :
    HornerSpec lim P := by
  rintro a _ l μ hseg rfl hd ha hpow d _
  refine ⟨hornerBody, hP, ?_⟩
  light_facts hs
  have hfits : ∀ i ≤ l.length, ((ofDigitList 10 (l.take i) : ℕ) : ℤ) < lim.word := fun i hi => by
    have hlt := ofDigitList_lt (b := 10) (l.take i) fun x hx => hd x (List.mem_of_mem_take hx)
    have hpow' : 10 ^ (l.take i).length ≤ 10 ^ l.length := Nat.pow_le_pow_right (by norm_num) (List.length_take_le' _ _)
    exact lt_of_lt_of_le (by exact_mod_cast hlt.trans_le hpow') hpow
  unfold tHorner; light_set (0 : ℕ); light_set (0 : ℕ)
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [a, l.length, i, (ofDigitList 10 (l.take i) : ℕ)], μ⟩) l.length rfl
    (fun i _ hi hσ => by
      subst hσ; have hcell : μ (a + i) = (l.getD i 0 : ℕ) := hseg.read hi
      have hnext : ((ofDigitList 10 (l.take (i + 1)) : ℕ) : ℤ) = (ofDigitList 10 (l.take i) : ℕ) * 10 + (l.getD i 0 : ℕ) := by
        exact_mod_cast ofDigitList_take_succ 10 l hi
      have hfit := hfits (i + 1) hi; generalize l.getD i 0 = digit at hcell hnext
      exact ⟨by light_side, by light_side, by light_side [hcell], by simp [update_frame_setLocal, hcell, hnext]⟩)
    (fun _ hσ => by
      subst hσ; refine ⟨by light_side, by light_side, ?_⟩
      light_set (ofDigitList 10 l : ℕ) using List.take_length; exact ⟨rfl, rfl⟩) (hT := le_rfl))

end Light.Sec4
