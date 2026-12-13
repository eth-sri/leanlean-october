module

public import ThreeSumApsp.Lang.Lib.NextPair
public import ThreeSumApsp.Programs.Sec3.Theorem17.Hashing.ZOrderFacts
public import ThreeSumApsp.Programs.Tasks
public import ThreeSumApsp.Spec.Sec3.Theorem17.Strassen

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def countZeroAdd : Stmt :=
  .set 10 (M (v 1 +' v 6)) ;;
  .ite (v 10 =' k 0) .skip (.set 10 (v 4 -' v 10)) ;;
  .set 9 (v 9 +' M (v 0 +' (k 2 *' M (v 2 +' v 7) +' M (v 2 +' v 8)) *' v 4 +' v 10))

def countZeroBody : Stmt :=
  .set 5 (v 3 *' v 3) ;; .set 7 (k 0) ;; .set 8 (k 0) ;; .set 9 (k 0) ;;
  .for 6 (v 5) (countZeroAdd ;; nextPair 7 8 3) ;; .set 0 (v 9)

def countZeroTime (n : ℕ) : ℕ := 60 * (n * n) + 30

def countTerm (n p : ℕ) (RM : List ℤ) (RAB : List ℕ) (i : ℕ) : ℤ :=
  RM.getD (zIdx (i / n) (i % n) * p + (p - RAB.getD i 0) % p) 0

structure CountZeroPre (lim : Limits) (μ : ℕ → ℤ) (rm rab mort n K p : ℕ) (RM : List ℤ)
    (RAB : List ℕ) (V : ℤ) : Prop where
  space_le : (lim.space : ℤ) ≤ lim.word
  mat : ArrayAt μ rm RM (4 ^ K * p) V lim.space
  res : IndexAt μ rab RAB (n * n) p lim.space
  table : ListAt μ mort (spreadList (2 ^ K)) (2 ^ K) lim.space
  n_le : n ≤ 2 ^ K
  rm_lt : rm + 4 ^ K * p < lim.space
  sum_le : ((n * n : ℕ) : ℤ) * V ≤ lim.word

private theorem countZeroAdd_spec {μ : ℕ → ℤ} {rm rab mort n K p t : ℕ} {RM : List ℤ} {RAB : List ℕ} {V : ℤ}
    (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) (ht : t < n * n) (S ex : ℤ)
    (hfits : |S + countTerm n p RM RAB t| ≤ lim.word) :
    Ends lim P d countZeroAdd ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, (t / n : ℕ), (t % n : ℕ), S, ex], μ⟩ 34
      fun σ' => ∃ ex' : ℤ, σ' = ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, (t / n : ℕ), (t % n : ℕ), S + countTerm n p RM RAB t, ex'], μ⟩ := by
  light_facts pre pre.mat pre.res pre.table
  have hrow : t / n < n := Nat.div_lt_of_lt_mul' ht
  have hcol : t % n < n := Nat.mod_lt_of_lt_mul ht
  have hreadA : μ (mort + t / n) = (spread (t / n) : ℕ) := seg_spreadList_get pre.table.seg (by omega)
  have hreadB : μ (mort + t % n) = (spread (t % n) : ℕ) := seg_spreadList_get pre.table.seg (by omega)
  have hreadR := pre.res.read ht; have hrho := pre.res.getD_lt ht
  have hidx : zIdx (t / n) (t % n) * p + (p - RAB.getD t 0) % p < 4 ^ K * p :=
    Nat.mul_add_lt_mul (zIdx_lt (by omega) (by omega)) (Nat.mod_lt _ (by omega))
  have hterm : μ (rm + (zIdx (t / n) (t % n) * p + (p - RAB.getD t 0) % p)) = countTerm n p RM RAB t := pre.mat.read hidx
  have hp : p ≤ 4 ^ K * p := Nat.le_mul_of_pos_left p (by positivity)
  replace hfits := abs_le.1 hfits
  generalize countTerm n p RM RAB t = term at *; generalize RAB.getD t 0 = rho at *
  unfold zIdx at hidx hterm; generalize t / n = a at *; generalize t % n = b at *
  generalize spread a = sa at *; generalize spread b = sb at *
  light_set (rho : ℕ) using hreadR
  refine Ends.next 8 ((Ends.iteLast
    (fun h0 => Ends.skip (by obtain rfl : rho = 0 := (by simpa using h0); rw [Nat.sub_zero, Nat.mod_self]; rfl))
    (fun h0 => Ends.setTo (p - rho : ℕ) (by have : rho ≠ 0 := (by simpa using h0); rw [Nat.mod_eq_of_lt (by omega)]; rfl)) :
    Ends lim P d (.ite (v 10 =' k 0) .skip (.set 10 (v 4 -' v 10))) _ 8
      (· = ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, a, b, S, ((p - rho) % p : ℕ)], μ⟩)).mono le_rfl fun _ h => ?_)
  subst h; generalize (p - rho) % p = s at hidx hterm
  have hidxZ : (2 * (sa : ℤ) + sb) * p + s < (4 ^ K * p : ℕ) := by exact_mod_cast hidx
  have hle : 2 * (sa : ℤ) + sb ≤ (2 * (sa : ℤ) + sb) * p := le_mul_of_one_le_right (by positivity) (by exact_mod_cast (by omega : 1 ≤ p))
  have haddr : ((rm : ℤ) + (2 * (sa : ℤ) + sb) * p + s).toNat = rm + ((2 * sa + sb) * p + s) := by
    rw [show (rm : ℤ) + (2 * (sa : ℤ) + sb) * p + s = ((rm + ((2 * sa + sb) * p + s) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  light_set (S + term) using hreadA, hreadB, haddr, hterm
  exact ⟨_, rfl⟩

theorem countZero_meets {μ : ℕ → ℤ} {q rm rab mort n K p : ℕ} {RM : List ℤ} {RAB : List ℕ} {V : ℤ}
    (hP : P[q]? = some countZeroBody) (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) :
    Meets lim P q d [rm, rab, mort, n, p] μ (countZeroTime n) fun r μ' => r = countBy n p RM RAB ∧ μ' = μ := by
  refine .of_body hP ?_
  light_facts pre pre.mat pre.res pre.table; unfold countZeroTime
  light_set (n * n : ℕ); light_set (0 : ℕ); light_set (0 : ℕ); light_set (0 : ℕ)
  refine Ends.next _ (Ends.for (fun t σ => ∃ ex : ℤ,
      σ = ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, (t / n : ℕ), (t % n : ℕ),
        ∑ i ∈ Finset.range t, countTerm n p RM RAB i, ex], μ⟩ ∧
      |∑ i ∈ Finset.range t, countTerm n p RM RAB i| ≤ t * V) (n * n) 48
    ⟨0, by rw [update_frame_setLocal, ← frame_append_zeros _ 1, Nat.zero_div, Nat.zero_mod]; rfl, by simp⟩
    (fun t _ ht _ ⟨ex, hσ, hsum⟩ => by
      subst hσ
      have hidx : zIdx (t / n) (t % n) * p + (p - RAB.getD t 0) % p < 4 ^ K * p :=
        Nat.mul_add_lt_mul (zIdx_lt (by have := Nat.div_lt_of_lt_mul' ht; omega) (by have := Nat.mod_lt_of_lt_mul ht; omega)) (Nat.mod_lt _ (by have := pre.res.getD_lt ht; omega))
      have hV : |countTerm n p RM RAB t| ≤ V := by unfold countTerm; rw [← pre.mat.read hidx]; exact pre.mat.abs_read_le hidx
      have hnew : |∑ i ∈ Finset.range (t + 1), countTerm n p RM RAB i| ≤ ((t + 1 : ℕ) : ℤ) * V := by
        rw [Finset.sum_range_succ]; refine (abs_add_le _ _).trans ?_; push_cast; linarith
      have hfits := hnew.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast ht) ((abs_nonneg _).trans hV)).trans pre.sum_le)
      rw [Finset.sum_range_succ] at hfits
      refine Ends.next 34 ((countZeroAdd_spec pre ht _ ex hfits).mono le_rfl fun _ ⟨ex', hσ'⟩ => ?_)
      subst hσ'; have hn : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at ht
      exact Ends.nextPair ⟨by simp, ex', by rw [update_frame_setLocal, Finset.sum_range_succ]; rfl, hnew⟩ hn (by omega) (by omega) rfl rfl rfl)
    (fun _ _ ⟨ex, hσ, _⟩ => by subst hσ; light_set (∑ i ∈ Finset.range (n * n), countTerm n p RM RAB i); exact ⟨(List.sum_map_range _ _).symm, rfl⟩)
    (fun _ _ _ _ ⟨_, hσ, _⟩ => by subst hσ; simp) (hT := le_rfl))

end Light.Sec3
