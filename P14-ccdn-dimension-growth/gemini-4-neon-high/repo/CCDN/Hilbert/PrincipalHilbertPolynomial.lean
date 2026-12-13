/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredHilbertPolynomial
public import Mathlib.RingTheory.Polynomial.HilbertPoly
import CCDN.ForMathlib.MvPolynomial
import CCDN.Hilbert.PlaneHilbert
import Mathlib.Tactic.Positivity

/-! The filtered Hilbert polynomial of a principal hypersurface. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Finset

private lemma principal_binomial_layer_sum (n d N : ℕ) (hN : d ≤ N) :
    (∑ i ∈ range d, (N + n - i).choose n) +
      (N - d + (n + 1)).choose (n + 1) = (N + (n + 1)).choose (n + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    have hi := ih (by omega)
    have hp := Nat.choose_succ_succ' (N - (d + 1) + (n + 1)) n
    rw [show N - (d + 1) + (n + 1) = N + n - d by omega,
      show N + n - d + 1 = N - d + (n + 1) by omega] at hp
    rw [show N - (d + 1) + (n + 1) = N + n - d by omega]; omega

theorem principal_filteredHilbertPolynomial_degree_leadingCoeff
    {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f ≠ 0) (hd : 0 < f.totalDegree) :
    HasAffineDimensionDegree (Ideal.span {f}) n f.totalDegree := by
  have hP : filteredHilbertPolynomial (Ideal.span {f}) =
      ∑ i ∈ range f.totalDegree, Polynomial.preHilbertPoly ℚ n i := by
    refine filteredHilbertPolynomial_eq_of_eventual _ _ ⟨f.totalDegree, fun N hN => ?_⟩
    have hr := principal_filtered_finrank f hf hN
    rw [finrank_restrictTotalDegree, finrank_restrictTotalDegree] at hr
    simp only [Fintype.card_fin] at hr
    rw [← Nat.choose_symm_add (a := n + 1) (b := N - f.totalDegree),
      ← Nat.choose_symm_add (a := n + 1) (b := N),
      Nat.add_comm (n + 1) (N - f.totalDegree), Nat.add_comm (n + 1) N] at hr
    have hs := principal_binomial_layer_sum n f.totalDegree N hN
    rw [show Module.finrank K (filteredCoordinateSpace (Ideal.span {f}) N) =
      ∑ i ∈ range f.totalDegree, (N + n - i).choose n by omega, Polynomial.eval_finsetSum, Nat.cast_sum]
    exact sum_congr rfl fun i hi =>
      Polynomial.preHilbertPoly_eq_choose_add_sub ℚ n (by have := mem_range.mp hi; omega)
  have hcoeff : (∑ i ∈ range f.totalDegree, Polynomial.preHilbertPoly ℚ n i).coeff n =
      (f.totalDegree : ℚ) / n.factorial := by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_preHilbertPoly_self,
      sum_const, card_range, nsmul_eq_mul, div_eq_mul_inv]
  have hdeg := le_antisymm
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_preHilbertPoly ℚ n i).le)
    (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; positivity))
  exact ⟨by rw [hP, hdeg], by rw [hP, Polynomial.leadingCoeff, hdeg, hcoeff]⟩

theorem principal_filteredHilbertPolynomial_natDegree {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f ≠ 0) (hd : 0 < f.totalDegree) :
    (filteredHilbertPolynomial (Ideal.span {f})).natDegree = n :=
  (principal_filteredHilbertPolynomial_degree_leadingCoeff f hf hd).natDegree_eq

theorem principal_filteredHilbertPolynomial_leadingCoeff {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f ≠ 0) (hd : 0 < f.totalDegree) :
    (filteredHilbertPolynomial (Ideal.span {f})).leadingCoeff = (f.totalDegree : ℚ) / n.factorial :=
  (principal_filteredHilbertPolynomial_degree_leadingCoeff f hf hd).leadingCoeff_eq

end
end CCDN
