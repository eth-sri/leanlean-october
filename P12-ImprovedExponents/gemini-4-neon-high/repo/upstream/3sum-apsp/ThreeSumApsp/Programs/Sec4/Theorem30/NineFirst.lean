module

public import ThreeSumApsp.Lang.Lib.Pass
public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec4.Theorem30.Contracts

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def fillRun (test : Cond) (c : ℕ) : Stmt :=
  .while test (.store (v 0 +' v 4) (k c) ;; .set 4 (v 4 +' k 1))

private theorem segN_wrote_const (μ : ℕ → ℤ) (dst c n : ℕ) :
    SegN (wrote μ dst (fun _ => (c : ℤ)) n) dst (List.replicate n c) := fun i hi => by
  rw [wrote_done (by simpa using hi)]; simp

theorem Ends.fillRun (hs : Std lim) {test : Cond} {c a i₀ cnt T : ℕ} {loc μ : ℕ → ℤ}
    {Q : State → Prop} (hc : c ≤ 100) (ha : a + (i₀ + cnt) < lim.space) (hstr : loc 0 = a) (hpos : loc 4 = i₀)
    (htest : ∀ j ≤ cnt, ∀ μ', test.Safe lim ⟨Function.update loc 4 ((i₀ + j : ℕ) : ℤ), μ'⟩ ∧
      (test.Holds ⟨Function.update loc 4 ((i₀ + j : ℕ) : ℤ), μ'⟩ ↔ j < cnt))
    (done : Q ⟨Function.update loc 4 ((i₀ + cnt : ℕ) : ℤ), wrote μ (a + i₀) (fun _ => (c : ℤ)) cnt⟩)
    (hT : cnt * (test.cost + 1 + 9) + (test.cost + 1) ≤ T := by light_time) :
    Ends lim P d (fillRun test c) ⟨loc, μ⟩ T Q := by
  light_facts hs
  exact Ends.whileBlock (fun j σ => σ = ⟨Function.update loc 4 ((i₀ + j : ℕ) : ℤ), wrote μ (a + i₀) (fun _ => (c : ℤ)) j⟩) cnt
    (by rw [wrote_zero, Nat.add_zero, ← hpos, Function.update_eq_self])
    (fun j _ hj hσ => by
      subst hσ; have haddr : ((a : ℤ) + ((i₀ : ℤ) + j)).toNat = a + i₀ + j := by omega
      exact ⟨(htest j hj.le _).1, (htest j hj.le _).2.2 hj, by light_side [hstr], by rw [← wrote_succ]; simp [hstr, haddr, add_assoc]⟩)
    (fun _ hσ => by subst hσ; exact ⟨(htest cnt le_rfl _).1, fun h => absurd ((htest cnt le_rfl _).2.1 h) (lt_irrefl _), done⟩) hT

def fillTail : Stmt := fillRun (v 4 +' v 10 <' v 1) 0 ;; fillRun (v 4 <' v 1) 9

theorem fillTail_spec (hs : Std lim) {μ : ℕ → ℤ} {a n i₀ need : ℕ} (ha : a + n < lim.space)
    (hfit : i₀ + need ≤ n) (loc : ℕ → ℤ) (hstr : loc 0 = a) (hlen : loc 1 = n) (hpos : loc 4 = i₀) (hneed : loc 10 = need) :
    Ends lim P d fillTail ⟨loc, μ⟩ (15 * (n - i₀) + 10) fun σ' =>
      σ'.loc = Function.update loc 4 n ∧ SegN σ'.mem (a + i₀) (nineFirst (n - i₀) need) ∧
        SameOutside μ σ'.mem (a + i₀) (n - i₀) := by
  have hw := hs.space_le; have hmid : i₀ + (n - i₀ - need) = n - need := by omega
  refine Ends.next _ (Ends.fillRun hs (a := a) (i₀ := i₀) (cnt := n - i₀ - need) (by norm_num) (by omega) hstr hpos
    (fun j hj μ' => by light_side [hlen, hneed]) ?_ (hT := le_rfl)) (by simp; omega)
  refine Ends.fillRun hs (a := a) (i₀ := n - need) (cnt := need) (by norm_num) (by omega)
    (by simpa using hstr) (by simp [hmid]) (fun j hj μ' => by simp [hlen]; omega) ?_ (by simp; omega)
  have hzeros := segN_wrote_const μ (a + i₀) 0 (n - i₀ - need)
  have hsame₀ : SameOutside μ (wrote μ (a + i₀) (fun _ => ((0 : ℕ) : ℤ)) (n - i₀ - need)) (a + i₀) (n - i₀ - need) := sameOutside_wrote le_rfl
  generalize wrote μ (a + i₀) (fun _ => ((0 : ℕ) : ℤ)) (n - i₀ - need) = μ₀ at hzeros hsame₀ ⊢
  have hsame₉ : SameOutside μ₀ (wrote μ₀ (a + (n - need)) (fun _ => ((9 : ℕ) : ℤ)) need) (a + (n - need)) need := sameOutside_wrote le_rfl
  refine ⟨by simp [Nat.sub_add_cancel (show need ≤ n by omega)], ?_, (hsame₀.mono le_rfl (by omega)).trans (hsame₉.mono (by omega) (by omega))⟩
  have hdst : a + i₀ + (List.map (fun x : ℕ => (x : ℤ)) (List.replicate (n - i₀ - need) 0)).length = a + (n - need) := by simp; omega
  rw [nineFirst, SegN, List.map_append, seg_append, hdst]; exact ⟨hzeros.keep, segN_wrote_const _ _ 9 _⟩

def nineFirstBody : Stmt := .set 4 (k 0) ;; .set 10 (v 2) ;; fillTail

theorem nineFirst_spec (hP : P[Proc.nineFirst]? = some nineFirstBody) (hs : Std lim) : NineFirstSpec lim P := by
  intro a n lo μ hlo ha d _; refine ⟨nineFirstBody, hP, ?_⟩
  have hword := hs.const_le; unfold tNineFirst; light_set (0 : ℕ); light_set lo
  exact (fillTail_spec hs (i₀ := 0) (need := lo) ha (by omega) _ rfl rfl rfl rfl).mono (by simp; omega) fun _ ⟨_, h⟩ => h

end Light.Sec4
