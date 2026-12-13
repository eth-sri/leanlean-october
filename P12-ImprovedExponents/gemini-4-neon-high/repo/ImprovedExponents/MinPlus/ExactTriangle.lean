module

public import ImprovedExponents.MinPlus.Comparison
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring.RingNF

@[expose] public section

namespace ImprovedExponents

open Finset

variable {n : ℕ}

def etIK (A : Fin n → Fin n → ℤ) (W ℓ : ℕ) (i k : Fin n) : ℤ := (A i k + W) / 2 ^ ℓ
def etKJ (B : Fin n → Fin n → ℤ) (W ℓ : ℕ) (k j : Fin n) : ℤ := (B k j + W) / 2 ^ ℓ
def etJI (t : Fin n → Fin n → ℤ) (W ℓ : ℕ) (r : ℤ) (j i : Fin n) : ℤ := r - (t i j + 2 * W) / 2 ^ ℓ
def lemmaFInstances (b : ℕ) : Finset (ℕ × ℤ) := insert (0, 1) (range (b + 1) ×ˢ {2, 3})

theorem exists_lt_iff_exists_exactTriangle (A B t : Fin n → Fin n → ℤ) {W b : ℕ}
    (hA : ∀ i k, |A i k| ≤ W) (hB : ∀ k j, |B k j| ≤ W) (hW : 2 * W < 2 ^ b)
    (ht : ∀ i j, -(2 * W : ℤ) ≤ t i j ∧ t i j + 2 * W < 2 ^ b) (i j : Fin n) :
    (∃ k, A i k + B k j < t i j) ↔ ∃ c ∈ lemmaFInstances b,
      ∃ k, etIK A W c.1 i k + etKJ B W c.1 k j + etJI t W c.1 c.2 j i = 0 := by
  have h1 (k : Fin n) : A i k + B k j < t i j ↔ ∃ c ∈ lemmaFInstances b,
      etIK A W c.1 i k + etKJ B W c.1 k j + etJI t W c.1 c.2 j i = 0 := by
    have hp := abs_le.mp (hA i k); have hq := abs_le.mp (hB k j)
    have hW' : (2 * W : ℤ) < 2 ^ b := by exact_mod_cast hW
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (by linarith : 0 ≤ A i k + W)
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (by linarith : 0 ≤ B k j + W)
    obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (by linarith [(ht i j).1] : 0 ≤ t i j + 2 * W)
    have hxb : x < 2 ^ b := by exact_mod_cast (by linarith : (x : ℤ) < 2 ^ b)
    have hyb : y < 2 ^ b := by exact_mod_cast (by linarith : (y : ℤ) < 2 ^ b)
    have hub : u < 2 ^ b := by exact_mod_cast (by linarith [(ht i j).2] : (u : ℤ) < 2 ^ b)
    rw [show A i k + B k j < t i j ↔ x + y < u by omega, add_lt_iff_shiftDiff hxb hyb hub]
    have hm (f : ℕ → ℤ) : (∃ c ∈ lemmaFInstances b, f c.1 = c.2) ↔
        f 0 = 1 ∨ ∃ ℓ ≤ b, f ℓ = 2 ∨ f ℓ = 3 := by
      simp only [lemmaFInstances, mem_insert, Prod.exists, Prod.mk.injEq, mem_product, mem_range,
        mem_singleton]
      constructor
      · rintro ⟨ℓ, r, ⟨rfl, rfl⟩ | ⟨hℓ, rfl | rfl⟩, hf⟩
        · exact Or.inl hf
        · exact Or.inr ⟨ℓ, by omega, Or.inl hf⟩
        · exact Or.inr ⟨ℓ, by omega, Or.inr hf⟩
      · rintro (h | ⟨ℓ, hℓ, h | h⟩)
        · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h⟩
        · exact ⟨ℓ, 2, Or.inr ⟨by omega, Or.inl rfl⟩, h⟩
        · exact ⟨ℓ, 3, Or.inr ⟨by omega, Or.inr rfl⟩, h⟩
    rw [← hm]
    refine exists_congr fun c => and_congr_right fun _ => ?_
    simp only [etIK, etKJ, etJI, shiftDiff, hx, hy, hu]
    have hdiv (z : ℕ) : (z : ℤ) / 2 ^ c.1 = ((z / 2 ^ c.1 : ℕ) : ℤ) := by norm_cast
    rw [hdiv x, hdiv y, hdiv u]; omega
  constructor
  · rintro ⟨k, hk⟩; obtain ⟨c, hc, h⟩ := (h1 k).1 hk; exact ⟨c, hc, k, h⟩
  · rintro ⟨c, hc, k, h⟩; exact ⟨k, (h1 k).2 ⟨c, hc, h⟩⟩

end ImprovedExponents
