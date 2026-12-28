module

public import Erdos408.Extraction.Defs
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Residue classes modulo products of distinct primes

* A system of congruences modulo the distinct primes of `V` is one congruence
  modulo `∏_{p ∈ V} p` (CRT).
* An interval `(A, t]` contains `(t - A)/M + O(1)` integers of each residue
  class modulo `M`; hence `(t - A)/∏_{p ∈ V} p + O(1)` solutions of each system.
-/

public section

namespace Erdos408

open Finset

/-- A residue class modulo `M ≥ 1` meets `(A, t]` in `(t - A)/M + O(1)` points. -/
lemma abs_card_filter_modEq_sub_le {M } (hM : 0 < M) {A t } (hAt : A ≤ t) (k) :
    |(((Ioc A t).filter (· ≡ k [MOD M])).card : ℝ) - (t - A) / M| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card A t hM k
  set α : ℚ := (A - k) / M
  set β : ℚ := (t - k) / M
  have hfl : ⌊α⌋ ≤ ⌊β⌋ := Int.floor_mono (by
      simp only [α, β]
      gcongr)
  rw [max_eq_left (by omega)] at h
  rw [show (((Ioc A t).filter (· ≡ k [MOD M])).card : ℝ) = ⌊β⌋ - ⌊α⌋ by exact_mod_cast h, show ((t : ℝ) - A) / M = β - α by
      simp only [α, β]
      push_cast
      field_simp
      ring, abs_le]
  have e1 : ⌊α⌋ ≤ (α : ℝ) := by exact_mod_cast Int.floor_le α
  have e2 : (α : ℝ) < ⌊α⌋ + 1 := by exact_mod_cast Int.lt_floor_add_one α
  have e3 : ⌊β⌋ ≤ (β : ℝ) := by exact_mod_cast Int.floor_le β
  have e4 : (β : ℝ) < ⌊β⌋ + 1 := by exact_mod_cast Int.lt_floor_add_one β
  grind

/-- A system of congruences modulo the distinct primes of `V` has
`(t - A)/∏_{p ∈ V} p + O(1)` solutions in `(A, t]`. -/
lemma abs_card_filter_forall_modEq_sub_le (V : Finset ℕ) (hV : ∀ p ∈ V, p.Prime) (a : ℕ → ℕ)
    {A t } (hAt : A ≤ t) :
    |(((Ioc A t).filter fun e => ∀ p ∈ V, e ≡ a p [MOD p]).card : ℝ) -
        (t - A) / ∏ p ∈ V, (p : ℝ)| ≤ 1 := by
  obtain ⟨k, hk⟩ := show ∃ k : ℕ, ∀ e : ℕ, (∀ p ∈ V, e ≡ a p [MOD p]) ↔ e ≡ k [MOD ∏ p ∈ V, p] by
      induction V using Finset.induction_on with
      | empty => exact ⟨0, fun e => by simp [Nat.modEq_one]⟩
      | insert q V hq ih =>
        obtain ⟨k, hk⟩ := ih fun p hp => hV p (mem_insert_of_mem hp)
        have hco : q.Coprime (∏ p ∈ V, p) := Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes (hV q (mem_insert_self q V)) (hV p (mem_insert_of_mem hp))).2 fun h => hq (h ▸ hp)
        obtain ⟨k', hk'q, hk'M⟩ := Nat.chineseRemainder hco (a q) k
        refine ⟨k', fun e => ?_⟩
        rw [prod_insert hq, ← Nat.modEq_and_modEq_iff_modEq_mul hco, forall_mem_insert, hk]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1.trans hk'q.symm, h2.trans hk'M.symm⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1.trans hk'q, h2.trans hk'M⟩
  have h := abs_card_filter_modEq_sub_le (prod_pos fun p hp => (hV p hp).pos) hAt k
  rw [show ((Ioc A t).filter fun e => ∀ p ∈ V, e ≡ a p [MOD p]) = (Ioc A t).filter (· ≡ k [MOD ∏ p ∈ V, p]) by grind]
  push_cast at h
  exact h
