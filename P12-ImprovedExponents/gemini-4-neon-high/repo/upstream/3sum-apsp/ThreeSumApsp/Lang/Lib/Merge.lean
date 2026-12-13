module

public import ThreeSumApsp.Lang.Lib.Seg
public import ThreeSumApsp.Lang.Tactics

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

def mergeTakeLeft : Stmt := .store (v 4 +' v 5 +' v 6) (M (v 0 +' v 5)) ;; .set 5 (v 5 +' k 1)
def mergeTakeRight : Stmt := .store (v 4 +' v 5 +' v 6) (M (v 2 +' v 6)) ;; .set 6 (v 6 +' k 1)

def mergeBody : Stmt :=
  .set 5 (k 0) ;; .set 6 (k 0) ;;
  .while (v 5 +' v 6 <' v 1 +' v 3)
    (.ite (v 5 <' v 1)
      (.ite (v 6 <' v 3) (.ite (M (v 2 +' v 6) <' M (v 0 +' v 5)) mergeTakeRight mergeTakeLeft) mergeTakeLeft)
      mergeTakeRight)

@[simp] def mergeTime (n : ℕ) : ℕ := 40 * n + 12

namespace Merge

structure Pre (lim : Limits) (μ : ℕ → ℤ) (a b dst : ℕ) (l r : List ℤ) : Prop where
  hw : (lim.space : ℤ) ≤ lim.word
  segL : Seg μ a l
  segR : Seg μ b r
  spaceL : a + l.length ≤ lim.space
  spaceR : b + r.length ≤ lim.space
  spaceD : dst + (l.length + r.length) ≤ lim.space
  sepL : Apart a l.length dst (l.length + r.length)
  sepR : Apart b r.length dst (l.length + r.length)

def Inv (μ : ℕ → ℤ) (a b dst : ℕ) (l r : List ℤ) (i j : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (out : List ℤ), σ = ⟨frame [a, l.length, b, r.length, dst, i, j], μ'⟩ ∧
    i ≤ l.length ∧ j ≤ r.length ∧ SameOutside μ μ' dst (l.length + r.length) ∧
    out.length = i + j ∧ Seg μ' dst out ∧ out ++ (l.drop i).merge (r.drop j) = l.merge r

def Taken (μ : ℕ → ℤ) (a b dst : ℕ) (l r : List ℤ) (t : ℕ) (σ : State) : Prop :=
  ∃ i j, i + j = t ∧ Inv μ a b dst l r i j σ

theorem _root_.Light.merge_meets {p a b dst : ℕ} {μ : ℕ → ℤ} {l r : List ℤ}
    (hp : P[p]? = some mergeBody) (C : Pre lim μ a b dst l r) :
    Meets lim P p d [a, l.length, b, r.length, dst] μ (mergeTime (l.length + r.length)) fun _ μ' =>
      Seg μ' dst (l.merge r) ∧ SameOutside μ μ' dst (l.length + r.length) := by
  light_facts C
  refine .of_body hp ?_; unfold mergeTime
  light_set (0 : ℕ); light_set (0 : ℕ)
  refine Ends.whileBlock (Taken μ a b dst l r) (l.length + r.length)
    ⟨0, 0, rfl, μ, [], rfl, Nat.zero_le _, Nat.zero_le _, .refl, rfl, Seg.nil, by simp⟩
    ?_ ?_ (by simp [mergeTakeLeft, mergeTakeRight]; omega)
  · rintro _ σ ht ⟨i, j, rfl, μ', out, rfl, hi, hj, same, hlen, seg, hout⟩
    have haddr : ((dst : ℤ) + i + j).toNat = dst + out.length := by omega
    have left : ∀ (hi' : i < l.length),
        (l.drop i).merge (r.drop j) = l[i] :: (l.drop (i + 1)).merge (r.drop j) →
        mergeTakeLeft.Runs lim ⟨frame [a, l.length, b, r.length, dst, i, j], μ'⟩ (Taken μ a b dst l r (i + j + 1)) :=
      fun hi' hm => by
        have hread : μ' (a + i) = l[i] := (same _ (by omega)).trans (C.segL.get hi')
        exact ⟨by light_side [mergeTakeLeft], i + 1, j, by omega, Function.update μ' (dst + out.length) l[i],
          out ++ [l[i]], by simp [mergeTakeLeft, update_frame_setLocal, haddr, hread], hi', hj,
          same.update ⟨by omega, by omega⟩ _, by simp; omega, seg.snoc _, by rw [← hout, hm]; simp⟩
    have right : ∀ (hj' : j < r.length),
        (l.drop i).merge (r.drop j) = r[j] :: (l.drop i).merge (r.drop (j + 1)) →
        mergeTakeRight.Runs lim ⟨frame [a, l.length, b, r.length, dst, i, j], μ'⟩ (Taken μ a b dst l r (i + j + 1)) :=
      fun hj' hm => by
        have hread : μ' (b + j) = r[j] := (same _ (by omega)).trans (C.segR.get hj')
        exact ⟨by light_side [mergeTakeRight], i, j + 1, by omega, Function.update μ' (dst + out.length) r[j],
          out ++ [r[j]], by simp [mergeTakeRight, update_frame_setLocal, haddr, hread], hi, hj',
          same.update ⟨by omega, by omega⟩ _, by simp; omega, seg.snoc _, by rw [← hout, hm]; simp⟩
    refine ⟨by light_side, by simp; omega, ?_⟩
    by_cases c1 : i < l.length
    · refine .ite_pos ?_
      by_cases c2 : j < r.length
      · have hL : μ' (a + i) = l[i] := (same _ (by omega)).trans (C.segL.get c1)
        have hR : μ' (b + j) = r[j] := (same _ (by omega)).trans (C.segR.get c2)
        refine .ite_pos ?_
        by_cases c3 : r[j] < l[i]
        · exact .ite_pos (right c2 (by rw [List.drop_eq_getElem_cons c1, List.drop_eq_getElem_cons c2, List.cons_merge_cons]; simp [not_le.2 c3]))
            (by simpa [hL, hR] using c3)
        · exact .ite_neg (left c1 (by rw [List.drop_eq_getElem_cons c1, List.drop_eq_getElem_cons c2, List.cons_merge_cons]; simp [not_lt.1 c3]))
            (by simpa [hL, hR] using c3)
      · exact .ite_neg (left c1 (by rw [List.drop_eq_nil_of_le (as := r) (by omega), List.merge_right, List.merge_right, List.drop_eq_getElem_cons c1]))
    · exact .ite_neg (right (by omega) (by rw [List.drop_eq_nil_of_le (by omega), List.nil_merge, List.nil_merge, List.drop_eq_getElem_cons (by omega)]))
  · rintro _ ⟨i, j, hij, μ', out, rfl, hi, hj, same, hlen, seg, hout⟩
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)] at hout
    exact ⟨by light_side, by simp; omega, by simpa [← hout] using seg, same⟩

end Merge

end Light
