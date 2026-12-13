module

public import ThreeSumApsp.Lang.Lib.Sieve
public import ThreeSumApsp.Lang.Lib.Sqrt
public import ThreeSumApsp.Programs.Tasks
public import ThreeSumApsp.Spec.Sec3.Theorem17.Hashing

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

abbrev InWindow (D p : ℕ) : Prop := D ≤ 4 * (p * p) ∧ p * p < D
abbrev inWindow (D : ℕ) (L : List ℕ) : List ℕ := L.filter fun p => InWindow D p

def primesKeep : Stmt :=
  .set 5 (M (v 0 +' v 4)) ;; .set 6 (v 5 *' v 5) ;; .set 4 (v 4 +' k 1) ;;
  .ite (v 1 ≤' k 4 *' v 6)
    (.ite (v 6 <' v 1) (.store (v 0 +' v 7) (v 5) ;; .set 7 (v 7 +' k 1)) .skip) .skip

def primesPass : Stmt :=
  .set 7 (k 0) ;; .set 4 (k 0) ;; .while (v 4 <' v 3) primesKeep ;; .set 0 (v 7)

def primesBody (pSqrt pSieve : ℕ) : Stmt :=
  .call pSqrt [v 1] 2 ;; .call pSieve [v 2, v 0, v 0 +' v 2] 3 ;; primesPass

def tPrimes (D : ℕ) : ℕ := 80 * (Nat.sqrt D ^ 3 + 1)

namespace Primes

structure Ctx (P : Program) (pSqrt pSieve : ℕ) : Prop where
  hSqrt : P[pSqrt]? = some sqrtBody
  hSieve : P[pSieve]? = some sieveBody

private def Sifted (μ : ℕ → ℤ) (dst D s : ℕ) (L : List ℕ) (j : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (p q : ℤ),
    σ = ⟨frame [dst, D, s, L.length, j, p, q, (inWindow D (L.take j)).length], μ'⟩ ∧
    SegN μ' dst (inWindow D (L.take j)) ∧ SegN μ' (dst + j) (L.drop j) ∧ SameOutside μ μ' dst L.length

private theorem keep_spec {μ : ℕ → ℤ} {dst D s j : ℕ} {L : List ℕ} {σ : State}
    (hw : (lim.space : ℤ) ≤ lim.word) (hD : ((4 * D + 4 : ℕ) : ℤ) ≤ lim.word)
    (hdst : dst + L.length ≤ lim.space) (hL : ∀ p ∈ L, p * p ≤ D) (hj : j < L.length)
    (h : Sifted μ dst D s L j σ) :
    Ends lim P d primesKeep σ primesKeep.blockCost (Sifted μ dst D s L (j + 1)) := by
  obtain ⟨μ', p₀, q₀, rfl, front, rest, same⟩ := h
  rw [List.drop_eq_getElem_cons hj] at rest
  obtain ⟨hread, hrest⟩ : μ' (dst + j) = (L[j] : ℕ) ∧ SegN μ' (dst + (j + 1)) (L.drop (j + 1)) := seg_cons.1 rest
  have hcnt : (inWindow D (L.take j)).length ≤ j := (List.length_filter_le _ _).trans (List.length_take_le _ _)
  have hsq : ((L[j] : ℕ) : ℤ) * (L[j] : ℕ) ≤ D := by exact_mod_cast hL _ (List.getElem_mem hj)
  have hsq0 : (0 : ℤ) ≤ ((L[j] : ℕ) : ℤ) * (L[j] : ℕ) := by positivity
  have hle : L[j] ≤ D := (Nat.le_mul_self _).trans (hL _ (List.getElem_mem hj))
  have htake : InWindow D L[j] → inWindow D (L.take (j + 1)) = inWindow D (L.take j) ++ [L[j]] := fun hin => by
    unfold inWindow; rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_cons_of_pos (by simpa using hin), List.filter_nil]
  have hpass : ¬ InWindow D L[j] → inWindow D (L.take (j + 1)) = inWindow D (L.take j) := fun hin => by
    unfold inWindow; rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_cons_of_neg (by simpa using hin), List.filter_nil, List.append_nil]
  unfold Sifted; generalize L[j] = p at *; generalize inWindow D (L.take j) = F at *
  push_cast at hD; unfold primesKeep
  refine Ends.setToThen (p : ℕ) (Ends.setToThen (p * p : ℕ) (Ends.setToThen (j + 1 : ℕ)
    (Ends.iteLast (fun hlow => Ends.iteLast (fun hhigh => by
        rw [htake ⟨by exact_mod_cast (by simpa [Cond.holds_le] using hlow : (D : ℤ) ≤ 4 * ((p : ℤ) * p)),
          by exact_mod_cast (by simpa using hhigh : (p : ℤ) * p < D)⟩]
        exact Ends.storeToThen (dst + F.length) p (Ends.setTo (F.length + 1 : ℕ)
          ⟨Function.update μ' (dst + F.length) p, p, (p * p : ℕ), by simp, front.snoc p,
           hrest.update_out (Or.inl (by omega)) _, same.update ⟨by omega, by omega⟩ _⟩))
      fun hnhigh => by
        rw [hpass fun hin => hnhigh (by simpa using (by exact_mod_cast hin.2 : (p : ℤ) * p < D))]
        exact Ends.skip ⟨μ', p, (p * p : ℕ), rfl, front, hrest, same⟩)
    fun hnlow => by
      rw [hpass fun hin => hnlow (by simpa [Cond.holds_le] using (by exact_mod_cast hin.1 : (D : ℤ) ≤ 4 * ((p : ℤ) * p)))]
      exact Ends.skip ⟨μ', p, (p * p : ℕ), rfl, front, hrest, same⟩))
    (by simp [abs_le, -abs_mul]; omega)) (by simp [Limits.Addr, abs_le, hread]; omega)

end Primes

theorem primes_spec {μ : ℕ → ℤ} {dst D pSqrt pSieve : ℕ} (C : Primes.Ctx P pSqrt pSieve)
    (hw : (lim.space : ℤ) ≤ lim.word) (hD : ((4 * D + 4 : ℕ) : ℤ) ≤ lim.word)
    (hdst : dst + (2 * Nat.sqrt D + 1) ≤ lim.space) (hd : d < lim.depth) :
    Ends lim P d (primesBody pSqrt pSieve) ⟨frame [dst, D], μ⟩ (tPrimes D) fun σ' =>
      σ'.loc 0 = ((primesList D).length : ℕ) ∧ SegN σ'.mem dst (primesList D) ∧
        SameOutside μ σ'.mem dst (2 * Nat.sqrt D + 1) := by
  have hfilt : inWindow D (Sieve.primesBelow (Nat.sqrt D + 1)) = primesList D :=
    List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((List.pairwise_le_range.filter _).filter _)
      (List.pairwise_le_range.filter _) <| (List.perm_ext_iff_of_nodup ((List.nodup_range.filter _).filter _)
        (List.nodup_range.filter _)).2 fun q => Iff.trans (by
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, sq]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Nat.lt_succ_of_le (Nat.le_sqrt.2 h.2.2.le), h.1⟩, h.2⟩⟩)
        (Spec.mem_primesList (D := D) (q := q)).symm
  have hsD : Nat.sqrt D ≤ D := Nat.sqrt_le_self D
  have hL : ∀ p ∈ Sieve.primesBelow (Nat.sqrt D + 1), p * p ≤ D := fun _ hp =>
    Nat.le_sqrt.1 (Nat.lt_succ_iff.1 (List.mem_range.1 (List.mem_filter.1 hp).1))
  have hlen : (Sieve.primesBelow (Nat.sqrt D + 1)).length ≤ Nat.sqrt D - 1 := by
    rcases Nat.eq_zero_or_pos (Nat.sqrt D) with h0 | hpos
    · rw [h0]; simp [Sieve.primesBelow_one]
    · have := Sieve.length_primesBelow_add_two_le (i := Nat.sqrt D + 1) (by omega); omega
  have htime : 18 * Nat.sqrt D + sieveTime (Nat.sqrt D) + 38 * (Sieve.primesBelow (Nat.sqrt D + 1)).length + 32 ≤
      80 * (Nat.sqrt D ^ 3 + 1) := by
    unfold sieveTime; generalize (Sieve.primesBelow (Nat.sqrt D + 1)).length = n at hlen ⊢
    generalize Nat.sqrt D = s at hlen ⊢
    rcases Nat.lt_or_ge s 2 with hs | hs
    · interval_cases s <;> simp at hlen ⊢ <;> omega
    · have hlog : 15 * s * (Nat.log 2 s + 5) ≤ 15 * s * (s + 4) :=
        Nat.mul_le_mul_left _ (by have := Nat.log_lt_self 2 (x := s) (by omega); omega)
      have hsq : 2 * (s * s) ≤ s ^ 3 := by rw [pow_succ, sq, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hs
      have hlin : 2 * s ≤ s * s := Nat.mul_le_mul_right _ hs
      have hmul : 15 * s * (s + 4) = 15 * (s * s) + 60 * s := by ring
      omega
  have hsqrt : Meets lim P pSqrt (d + 1) [D] μ (18 * Nat.sqrt D + 12) fun r μ' => r = Nat.sqrt D ∧ μ' = μ :=
    sqrt_meets C.hSqrt μ (by push_cast at hD ⊢; omega)
  have hsieve := sieve_meets (μ := μ) (d := d + 1) (out := dst) (fr := dst + Nat.sqrt D) C.hSieve
    ⟨hw, by push_cast at hD ⊢; omega, le_rfl, by omega⟩
  rw [Sieve.sort_primesLE, ← Sieve.length_primesBelow] at hsieve
  rw [← hfilt, tPrimes]; generalize Sieve.primesBelow (Nat.sqrt D + 1) = L at *; generalize Nat.sqrt D = s at *
  refine Ends.callToThen hsqrt ?_; rintro _ μ₀ ⟨rfl, hμ₀⟩
  obtain rfl : μ = μ₀ := hμ₀.symm
  refine Ends.callToThen hsieve ?_; rintro _ μ₁ ⟨rfl, seg, kept⟩
  have hpass : Ends lim P d primesPass ⟨frame [dst, D, s, L.length], μ₁⟩ (38 * L.length + 10) fun σ' =>
      σ'.loc 0 = ((inWindow D L).length : ℕ) ∧ SegN σ'.mem dst (inWindow D L) ∧ SameOutside μ₁ σ'.mem dst L.length := by
    refine Ends.setToThen (0 : ℕ) (Ends.setToThen (0 : ℕ) (Ends.next _ (Ends.whileConst
      (Primes.Sifted μ₁ dst D s L) L.length primesKeep.blockCost
      ⟨μ₁, 0, 0, by simp, by rw [List.take_zero]; exact Seg.nil, by simpa using seg, .refl⟩
      (fun j σ hj h => by have hr := Primes.keep_spec (P := P) (d := d) hw hD (by omega) hL hj h; obtain ⟨_, _, _, rfl, -⟩ := h; exact ⟨by light_side, by light_side, hr⟩)
      (fun _ h => by rw [Primes.Sifted, List.take_length] at h; obtain ⟨_, _, _, rfl, front, -, same⟩ := h; exact ⟨by light_side, by light_side, Ends.setTo ((inWindow D L).length : ℕ) ⟨by simp, front, same⟩ (by simp) (by simp [primesKeep]; omega)⟩)
      le_rfl) (by simp [primesKeep]; omega)))
  refine hpass.mono (by light_time) ?_; rintro _ ⟨hc, front, same⟩
  exact ⟨hc, front, kept.then same fun b hb => ⟨⟨by omega, by omega⟩, by omega⟩⟩

end Light.Sec3
