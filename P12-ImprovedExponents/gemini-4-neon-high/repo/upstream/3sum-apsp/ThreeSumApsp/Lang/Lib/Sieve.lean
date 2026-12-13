module

public import ThreeSumApsp.Lang.Lib.Seg
public import ThreeSumApsp.Lang.Tactics
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Sieve

def primesBelow (c : ℕ) : List ℕ := (List.range c).filter fun q => q.Prime

theorem primesBelow_one : primesBelow 1 = [] := rfl

private theorem primesBelow_succ {c : ℕ} :
    primesBelow (c + 1) = if c.Prime then primesBelow c ++ [c] else primesBelow c := by
  by_cases h : c.Prime <;> simp [primesBelow, List.range_succ, List.filter_append, h]

theorem length_primesBelow_add_two_le {i : ℕ} (hi : 2 ≤ i) : (primesBelow i).length + 2 ≤ i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i _ ih => rw [primesBelow_succ]; split_ifs <;> simp <;> omega

theorem sort_primesLE (m : ℕ) : (Nat.primesLE m).sort (· ≤ ·) = primesBelow (m + 1) :=
  List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (List.pairwise_le_range.filter _)
    ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_range.filter _)).2
      fun _ => by simp [Nat.mem_primesLE])

theorem length_primesBelow (m : ℕ) : (primesBelow (m + 1)).length = (Nat.primesLE m).card := by
  rw [← sort_primesLE, Finset.length_sort]

private def Marked (c j : ℕ) : Prop := ∃ p, p.Prime ∧ p < c ∧ p ∣ j ∧ p < j

private theorem prime_iff_not_marked {i : ℕ} (hi : 2 ≤ i) : i.Prime ↔ ¬ Marked i i :=
  ⟨fun h ⟨p, hp, hlt, hdvd, _⟩ => absurd ((Nat.prime_dvd_prime_iff_eq hp h).1 hdvd) (by omega),
   fun h => by_contra fun hn =>
     have hlt := (Nat.not_prime_iff_minFac_lt hi).1 hn
     h ⟨i.minFac, Nat.minFac_prime (by omega), hlt, Nat.minFac_dvd i, hlt⟩⟩

private theorem sum_div_pow_le (m k : ℕ) : ∑ r ∈ Finset.range (2 ^ k - 1), m / (r + 1) ≤ k * m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := Nat.one_le_two_pow (n := k)
    rw [show 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k by rw [pow_succ]; omega, Finset.sum_range_add]
    have hb : ∑ x ∈ Finset.range (2 ^ k), m / (2 ^ k - 1 + x + 1) ≤ m :=
      (Finset.sum_le_sum (g := fun _ => m / 2 ^ k) fun _ _ => Nat.div_le_div_left (by omega) (by positivity)).trans
        (by simpa using Nat.mul_div_le m (2 ^ k))
    have : (k + 1) * m = k * m + m := by ring
    omega

def clear : Stmt := .set 3 (k 0) ;; .while (v 3 ≤' v 0) (.store (v 2 +' v 3) (k 0) ;; .set 3 (v 3 +' k 1))
def mark : Stmt := .while (v 4 ≤' v 0) (.store (v 2 +' v 4) (k 1) ;; .set 4 (v 4 +' v 3))
def take : Stmt := .store (v 1 +' v 5) (v 3) ;; .set 5 (v 5 +' k 1) ;; .set 4 (v 3 +' v 3) ;; mark
def round : Stmt := .ite (M (v 2 +' v 3) =' k 0) take .skip ;; .set 3 (v 3 +' k 1)

def _root_.Light.sieveBody : Stmt :=
  clear ;; .set 3 (k 2) ;; .set 5 (k 0) ;; .while (v 3 ≤' v 0) round ;; .set 0 (v 5)

def _root_.Light.sieveTime (m : ℕ) : ℕ := 15 * m * (Nat.log 2 m + 5) + 35

structure Pre (lim : Limits) (m out fr : ℕ) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  word : ((2 * m + 2 : ℕ) : ℤ) ≤ lim.word
  out : out + m ≤ fr
  free : fr + (m + 1) ≤ lim.space

private def Sieved (μ : ℕ → ℤ) (m out fr i c : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (J : ℕ), σ = ⟨frame [m, out, fr, i, J, (primesBelow c).length], μ'⟩ ∧
    SegN μ' out (primesBelow c) ∧ (∀ j ≤ m, μ' (fr + j) = 0 ↔ ¬ Marked c j) ∧
    SameOutside2 μ μ' out m fr (m + 1)

private theorem mark_ends {μ : ℕ → ℤ} {m out fr i cnt : ℕ} (pre : Pre lim m out fr) (hi : 1 ≤ i) (him : i ≤ m) :
    Ends lim P d mark ⟨frame [m, out, fr, i, (2 * i : ℕ), cnt], μ⟩ (15 * (m / i) + 6) fun σ' =>
      ∃ J μ', m < J ∧ σ' = ⟨frame [m, out, fr, i, J, cnt], μ'⟩ ∧
        (∀ j ≤ m, μ' (fr + j) = if i ∣ j ∧ i < j ∧ j < J then 1 else μ (fr + j)) ∧
        SameOutside μ μ' fr (m + 1) := by
  light_facts pre
  have hq : 1 ≤ m / i := (Nat.le_div_iff_mul_le hi).2 (by omega)
  let M (J : ℕ) (σ : State) : Prop := ∃ μ' : ℕ → ℤ, σ = ⟨frame [m, out, fr, i, J, cnt], μ'⟩ ∧
    (∀ j ≤ m, μ' (fr + j) = if i ∣ j ∧ i < j ∧ j < J then 1 else μ (fr + j)) ∧ SameOutside μ μ' fr (m + 1)
  refine Ends.whileBlock (fun t => M ((t + 2) * i)) (m / i - 1)
    ⟨μ, by simp, fun j _ => (if_neg fun ⟨hd, h1, h2⟩ => absurd (Nat.le_of_lt_add_of_dvd (by omega : j < i + i) hd dvd_rfl) (by omega)).symm, .refl⟩
    ?_ ?_ (by light_time)
  · rintro t _ ht ⟨μ', rfl, htab, same⟩
    have hle : (t + 2) * i ≤ m := (Nat.le_div_iff_mul_le hi).1 (by omega)
    have hlt : i < (t + 2) * i := lt_of_lt_of_le (by omega : i < 2 * i) (Nat.mul_le_mul_right i (show 2 ≤ t + 2 by omega))
    have hJ : i ∣ (t + 2) * i := Dvd.intro_left _ rfl
    rw [show (t + 1 + 2) * i = (t + 2) * i + i by ring]
    generalize (t + 2) * i = J at hle hlt hJ htab ⊢
    refine ⟨by light_side, by light_side, by light_side, Function.update μ' (fr + J) 1,
      by simp [update_frame_setLocal], fun j hj => ?_, same.update ⟨by omega, by omega⟩ _⟩
    by_cases hjJ : j = J
    · subst hjJ; rw [Function.update_self, if_pos ⟨hJ, hlt, by omega⟩]
    · rw [Function.update_of_ne (by omega), htab j hj]
      by_cases hdvd : i ∣ j
      · simp only [hdvd, true_and, show j < J + i ↔ j < J from ⟨fun h => lt_of_le_of_ne (Nat.le_of_lt_add_of_dvd h hdvd hJ) hjJ, fun h => by omega⟩]
      · simp only [hdvd, false_and]
  · rintro _ ⟨μ', rfl, htab, same⟩
    have hgt : m < (m / i - 1 + 2) * i := by
      rw [show m / i - 1 + 2 = m / i + 1 by omega]; exact (Nat.div_lt_iff_lt_mul hi).1 (Nat.lt_succ_self _)
    generalize (m / i - 1 + 2) * i = J at hgt htab
    exact ⟨by light_side, by light_side, J, μ', hgt, rfl, htab, same⟩

theorem _root_.Light.sieve_meets {p m out fr : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some sieveBody) (pre : Pre lim m out fr) :
    Meets lim P p d [m, out, fr] μ (sieveTime m) fun r μ' =>
      r = ((Nat.primesLE m).card : ℤ) ∧ SegN μ' out ((Nat.primesLE m).sort (· ≤ ·)) ∧
        SameOutside2 μ μ' out m fr (m + 1) := by
  light_facts pre
  have hsum : ∑ r ∈ Finset.range (m - 1), m / (r + 2) ≤ (Nat.log 2 m + 1) * m := by
    have h1 : ∑ r ∈ Finset.range (m - 1), m / (r + 2) ≤ ∑ r ∈ Finset.range (m - 1 + 1), m / (r + 1) := by
      rw [Finset.sum_range_succ']; exact Nat.le_add_right _ _
    have h2 : ∑ r ∈ Finset.range (m - 1 + 1), m / (r + 1) ≤ ∑ r ∈ Finset.range (2 ^ (Nat.log 2 m + 1) - 1), m / (r + 1) := by
      refine Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 ?_)
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m
      have : 2 ≤ 2 ^ (Nat.log 2 m + 1) := (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp only [Nat.succ_eq_add_one] at *; omega
    exact h1.trans (h2.trans (sum_div_pow_le m _))
  set lt := ∑ r ∈ Finset.range (m - 1), (5 + 1 + (15 * (m / (r + 2)) + 30)) + (5 + 1)
  have htime : 15 * m + 23 + 4 + lt + 2 ≤ sieveTime m := by
    have : 15 * m * (Nat.log 2 m + 5) = 15 * ((Nat.log 2 m + 1) * m) + 60 * m := by ring
    simp only [lt, sieveTime, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]; omega
  refine .of_body hp ?_
  -- clear
  have hclear : Ends lim P d clear ⟨frame [m, out, fr], μ⟩ (15 * m + 23)
      fun σ => ∃ μ', σ = ⟨frame [m, out, fr, m + 1], μ'⟩ ∧ (∀ i < m + 1, μ' (fr + i) = 0) ∧ SameOutside μ μ' fr (m + 1) := by
    unfold clear; light_set (0 : ℕ)
    refine Ends.whileBlock (fun j σ => ∃ μ', σ = ⟨frame [m, out, fr, j], μ'⟩ ∧ (∀ i < j, μ' (fr + i) = 0) ∧ SameOutside μ μ' fr (m + 1))
      (m + 1) ⟨μ, rfl, fun _ hi => absurd hi (by omega), .refl⟩ ?_ (fun _ ⟨μ', h, hz, hs⟩ => h ▸ ⟨by light_side, by light_side, μ', rfl, hz, hs⟩)
    rintro j _ hj ⟨μ', rfl, hz, hs⟩
    refine ⟨by light_side, by light_side, by light_side, Function.update μ' (fr + j) 0,
      by simp [update_frame_setLocal], fun i hi => ?_, hs.update ⟨by omega, by omega⟩ _⟩
    by_cases h : i = j
    · simp [h]
    · rw [Function.update_of_ne (by omega)]; exact hz i (by omega)
  light_piece hclear with _ ⟨μ₁, rfl, hzero, same⟩
  light_set (2 : ℕ); light_set (0 : ℕ)
  refine Ends.next lt ((Ends.while (fun r => Sieved μ m out fr (r + 2) (r + 2)) (m - 1)
    (fun r => 15 * (m / (r + 2)) + 30) ?_ ?_ ?_).mono (le_of_eq (by simp [lt])) fun _ h => h)
  · rw [Sieved, show primesBelow 2 = [] by decide]
    exact ⟨μ₁, 0, rfl, Seg.nil, fun j hj => by simp [hzero j (by omega), show ¬ Marked 2 j from fun ⟨p, hp, h2, _⟩ => absurd hp.two_le (by omega)],
      SameOn.mono same fun _ hb => hb.2⟩
  · rintro r _ hr ⟨μ', J, rfl, seg, htab, kept⟩
    set i := r + 2
    have hi : 2 ≤ i := by omega
    have him : i ≤ m := by omega
    refine ⟨by light_side, by light_side, ?_⟩
    unfold round
    refine Ends.iteThen (fun hc => ?_) fun hc => ?_
    · have hprime : i.Prime := (prime_iff_not_marked hi).2 ((htab i him).1 (by simpa using hc))
      have hcnt := length_primesBelow_add_two_le hprime.two_le
      unfold take
      light_store (out + (primesBelow i).length) i
      light_set ((primesBelow i).length + 1 : ℕ)
      light_set (2 * i : ℕ)
      light_piece (mark_ends pre hprime.one_le him) with _ ⟨J', μ'', hJ', rfl, htab', same'⟩
      refine Ends.setTo (i + 1 : ℕ) ?_
      have hp' : primesBelow (i + 1) = primesBelow i ++ [i] := by rw [primesBelow_succ, if_pos hprime]
      rw [Sieved, show r + 1 + 2 = i + 1 by omega, hp']
      refine ⟨μ'', J', by simp,
        (seg.snoc i).keep (SameOn.mono same' fun _ hb => .inl (by simp at hb; omega)), fun j hj => ?_,
        (kept.write (by omega) _).then same' fun _ hb => ⟨hb, hb.2⟩⟩
      rw [htab' j hj, Function.update_of_ne (by omega)]
      have hm : Marked (i + 1) j ↔ Marked i j ∨ (i ∣ j ∧ i < j) :=
        ⟨fun ⟨p, hp, hlt, h1, h2⟩ => if hpi : p = i then .inr ⟨hpi ▸ h1, hpi ▸ h2⟩ else .inl ⟨p, hp, by omega, h1, h2⟩,
         fun h => h.elim (fun ⟨p, hp, hlt, h1, h2⟩ => ⟨p, hp, by omega, h1, h2⟩) fun ⟨h1, h2⟩ => ⟨i, hprime, by omega, h1, h2⟩⟩
      rw [hm]; by_cases hmul : i ∣ j ∧ i < j
      · simp [hmul, show j < J' by omega]
      · rw [if_neg fun h => hmul ⟨h.1, h.2.1⟩, htab j hj]; tauto
    · have hprime : ¬ i.Prime := fun hp => (by simpa using hc : μ' (fr + i) ≠ 0) ((htab i him).2 ((prime_iff_not_marked hi).1 hp))
      refine Ends.skipThen (Ends.setTo (i + 1 : ℕ) ?_)
      have hp' : primesBelow (i + 1) = primesBelow i := by rw [primesBelow_succ, if_neg hprime]
      rw [Sieved, show r + 1 + 2 = i + 1 by omega, hp']
      exact ⟨μ', J, rfl, seg, fun j hj => (htab j hj).trans (Iff.not ⟨fun ⟨p, hp, hlt, h1, h2⟩ =>
        ⟨p, hp, by have : p ≠ i := fun e => hprime (e ▸ hp); omega, h1, h2⟩, fun ⟨p, hp, hlt, h1, h2⟩ => ⟨p, hp, by omega, h1, h2⟩⟩).symm, kept⟩
  · rintro _ ⟨μ', J, rfl, seg, -, kept⟩
    have hlist : primesBelow (m - 1 + 2) = primesBelow (m + 1) := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · decide
      · rw [show m - 1 + 2 = m + 1 by omega]
    rw [hlist] at seg
    refine ⟨by light_side, by light_side, ?_⟩
    light_set ((primesBelow (m + 1)).length : ℕ) using hlist
    exact ⟨by simp [← sort_primesLE, Finset.length_sort], by rw [sort_primesLE]; exact seg, kept⟩

end Sieve

end Light
