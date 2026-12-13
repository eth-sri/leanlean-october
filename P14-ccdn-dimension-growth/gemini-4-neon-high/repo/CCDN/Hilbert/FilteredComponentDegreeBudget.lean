/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredPrimeDecomposition
import CCDN.Algebra.BinomialSectionBound
import CCDN.Hilbert.FilteredComponentRank

/-! Additivity of the leading filtered dimension bounds the total degree of minimal-prime components. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem polynomialSection_minimalPrime_curveDegree_sum_le
    (f g : CoordinatePolynomial 3) (hf : Irreducible f) (hfg : ¬ f ∣ g)
    (d : minimalPrimeComponents (polynomialSectionIdeal f g) → ℕ)
    (hdegree : ∀ P, HasAffineCurveDegree P.1 (d P)) :
    ∑ P, d P ≤ f.totalDegree * g.totalDegree := by
  classical
  let I := polynomialSectionIdeal f g
  let C := f.totalDegree * g.totalDegree
  let N₀ := f.totalDegree + g.totalDegree
  obtain ⟨D, hD⟩ := minimalPrimeComponents_filtered_rank_lower I
  choose Nᵢ cᵢ hNᵢ using hdegree
  let Nmax := Finset.univ.sup Nᵢ
  let c := ∑ P, cᵢ P
  let E := ∑ P, d P
  have hsum (N : ℕ) (hN : Nmax ≤ N) :
      ((∑ P : minimalPrimeComponents I, Module.finrank ℚ (filteredCoordinateSpace P.1 N) : ℕ) : ℤ) =
        (E : ℤ) * N + c := by
    push_cast
    calc _ = ∑ P, ((d P : ℤ) * N + cᵢ P) :=
          Finset.sum_congr rfl fun P _ => hNᵢ P N ((Finset.le_sup (Finset.mem_univ P)).trans hN)
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.sum_mul, E, c, Nat.cast_sum]
  by_contra h
  let N := C * (D + 1) + c.natAbs + Nmax + N₀ + 1
  have hupper : Module.finrank ℚ (filteredCoordinateSpace I (D + N)) ≤ C * (D + N + 1) := by
    simpa only [Nat.choose_one_right, Nat.add_comm 1, C] using
      filteredCoordinateSpace_codim_two_bound (n := 1) hf.prime hfg I
        (polynomialSectionIdeal_first_mem f g) (polynomialSectionIdeal_second_mem f g)
        (show f.totalDegree + g.totalDegree ≤ D + N by dsimp only [N, N₀]; omega)
  have hboundZ : (E : ℤ) * N + c ≤ (C : ℤ) * (D + N + 1) := by
    rw [← hsum N (by dsimp [N]; omega)]; exact_mod_cast (hD N).trans hupper
  have hmul : ((C : ℤ) + 1) * N ≤ (E : ℤ) * N := by
    exact_mod_cast Nat.mul_le_mul_right N (show C + 1 ≤ E by dsimp only [E, C, I]; omega)
  have hh : -c ≤ ((-c).natAbs : ℤ) := Int.le_natAbs
  rw [Int.natAbs_neg] at hh
  have hNeq : (N : ℤ) = C * (D + 1) + c.natAbs + Nmax + N₀ + 1 := by simp [N]
  nlinarith

end
end CCDN
