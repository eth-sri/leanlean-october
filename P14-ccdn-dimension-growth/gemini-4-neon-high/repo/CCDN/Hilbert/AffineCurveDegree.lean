/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredIntersection

/-! The affine Hilbert degree of a curve. -/

@[expose] public section

namespace CCDN

abbrev CoordinatePolynomial (n : ℕ) := MvPolynomial (Fin n) ℚ

noncomputable def affineHilbertFunction {n : ℕ} (I : Ideal (CoordinatePolynomial n))
    (M : ℕ) : ℕ := Module.finrank ℚ (filteredCoordinateSpace I M)

def HasAffineCurveDegree {n : ℕ} (I : Ideal (CoordinatePolynomial n)) (d : ℕ) : Prop :=
  ∃ N : ℕ, ∃ c : ℤ, ∀ M : ℕ, N ≤ M →
    (affineHilbertFunction I M : ℤ) = (d : ℤ) * M + c

theorem affineCurveDegree_unique {n : ℕ} {I : Ideal (CoordinatePolynomial n)} {d e : ℕ}
    (hd : HasAffineCurveDegree I d) (he : HasAffineCurveDegree I e) : d = e := by
  obtain ⟨N, c, hN⟩ := hd; obtain ⟨P, k, hP⟩ := he
  have := hN (max N P) (le_max_left _ _); have := hP (max N P) (le_max_right _ _)
  have := hN (max N P + 1) (by omega); have := hP (max N P + 1) (by omega)
  push_cast at *; exact_mod_cast (show (d : ℤ) = e by nlinarith)

lemma eventual_linear_slope_le (f g : ℕ → ℕ) (a b : ℕ)
    (hf : ∃ N : ℕ, ∃ c : ℤ, ∀ n ≥ N, (f n : ℤ) = (a : ℤ) * n + c)
    (hg : ∃ N : ℕ, ∃ c : ℤ, ∀ n ≥ N, (g n : ℤ) = (b : ℤ) * n + c)
    (hle : ∀ n, f n ≤ g n) : a ≤ b := by
  obtain ⟨N₀, c, hc⟩ := hf; obtain ⟨N₁, e, he⟩ := hg
  by_contra hbad
  let N := N₀ + N₁ + c.natAbs + e.natAbs + 1
  have hh : (a : ℤ) * N + c ≤ (b : ℤ) * N + e := by
    rw [← hc N (by dsimp [N]; omega), ← he N (by dsimp [N]; omega)]; exact_mod_cast hle N
  have hmul : ((b : ℤ) + 1) * N ≤ (a : ℤ) * N := by
    exact_mod_cast Nat.mul_le_mul_right N (show b + 1 ≤ a by omega)
  have hce : -c ≤ ((-c).natAbs : ℤ) := Int.le_natAbs
  rw [Int.natAbs_neg] at hce
  have := Int.le_natAbs (a := e)
  have : (N : ℤ) = N₀ + N₁ + c.natAbs + e.natAbs + 1 := by simp [N]
  nlinarith

end CCDN
