/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredHilbertPolynomial
import CCDN.Hilbert.PolynomialComparison
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.Tactic.Positivity

/-! Polynomial parameters of degree at most q have function-field degree at most d * q^m. -/

@[expose] public section
namespace CCDN
noncomputable section

theorem hilbert_scaled_block_count_le_multiplicity
    {K σ : Type*} [Field K] [Fintype σ] [LinearOrder σ]
    (I : Ideal (MvPolynomial σ K)) (hI : I ≠ ⊤) (m d r D q : ℕ) (hq : 0 < q)
    (hdimdeg : HasAffineDimensionDegree I m d)
    (hlow : ∀ N, r * (m + N).choose m ≤
      Module.finrank K (filteredCoordinateSpace I (D + q * N))) : r ≤ d * q ^ m := by
  obtain ⟨hdim, hdegree⟩ := hdimdeg
  by_cases hr : r = 0
  · omega
  let P := Polynomial.C (r : ℚ) * Polynomial.preHilbertPoly ℚ m 0
  let L := Polynomial.C (q : ℚ) * Polynomial.X + Polynomial.C (D : ℚ)
  let Q := (filteredHilbertPolynomial I).comp L
  have hLdeg : L.natDegree = 1 := by
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul (by positivity), Polynomial.natDegree_X]
  have hPdeg : P.natDegree = m := by
    rw [Polynomial.natDegree_C_mul (by exact_mod_cast hr), Polynomial.natDegree_preHilbertPoly]
  have hQdeg : Q.natDegree = m := by simp only [Q, Polynomial.natDegree_comp, hLdeg, mul_one, hdim]
  have hPlc : P.leadingCoeff = (r : ℚ) / m.factorial := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_preHilbertPoly, div_eq_mul_inv]
  have hQlc : Q.leadingCoeff = (filteredHilbertPolynomial I).leadingCoeff * (q : ℚ) ^ m := by
    rw [Polynomial.leadingCoeff_comp (by rw [hLdeg]; exact one_ne_zero),
      show L.leadingCoeff = q by rw [Polynomial.leadingCoeff, hLdeg]; simp [L], hdim]
  obtain ⟨M, hM⟩ := filteredHilbertPolynomial_spec I
  have hh := polynomial_leadingCoeff_le_of_eventual_nat_eval_le P Q (by rw [hPlc]; positivity)
    (hQlc ▸ mul_pos (filteredHilbertPolynomial_leadingCoeff_pos I hI) (by positivity))
    (hPdeg.trans hQdeg.symm) ⟨M, fun N hN => by
      simp only [P, Q, L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      rw [Polynomial.preHilbertPoly_eq_choose_add_sub ℚ m (by omega : 0 ≤ N + m),
        show (q : ℚ) * N + D = ((D + q * N : ℕ) : ℚ) by push_cast; ring, hM (D + q * N) (by nlinarith)]
      simp only [Nat.sub_zero, Nat.add_comm N m]; exact_mod_cast hlow N⟩
  rw [hPlc, hQlc, hdegree] at hh
  have hqbound : (r : ℚ) ≤ (d : ℚ) * q ^ m :=
    (div_le_div_iff_of_pos_right (by positivity : (0 : ℚ) < m.factorial)).mp (by convert hh using 1; ring)
  exact_mod_cast hqbound

end
end CCDN
