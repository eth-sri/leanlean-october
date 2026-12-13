/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.MonomialEvaluationMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Int

/-! Archimedean determinant bounds retaining each monomial's own degree.
Their exponent is the sum of column degrees, not rank times the cutoff. -/

@[expose] public section
namespace CCDN
noncomputable section
open Finset Matrix

private theorem abs_det_le_factorial_mul_column_bounds {s : ℕ}
    (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ)
    (hA : ∀ i j, |A i j| ≤ b j) :
    |A.det| ≤ (s.factorial : ℝ) * ∏ j, b j := by
  let abv : AbsoluteValue ℝ ℝ := AbsoluteValue.abs
  calc
    |A.det| ≤ ∑ σ : Equiv.Perm (Fin s),
        abv (Equiv.Perm.sign σ • ∏ j, A (σ j) j) := by
      rw [Matrix.det_apply]
      exact abv.sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin s), ∏ j, |A (σ j) j| := by
      apply sum_congr rfl
      aesop
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), ∏ j, b j := by
      apply sum_le_sum
      intro σ _
      exact prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hA (σ j) j)
    _ = _ := by simp [Fintype.card_perm]

/-- Constraining one coordinate by `B/ρ` saves its exact total exponent. -/
theorem weighted_evaluation_det_log_bound {n s M : ℕ}
    (mon : Fin s → (Fin n →₀ ℕ)) (hm : ∀ j, (mon j).degree = M)
    (z : Fin s → IntPoint n) {B ρ : ℝ} (hB : 1 ≤ B) (hz : ∀ i, InBox (z i) B)
    (u : Fin n) (hρ : 0 < ρ) (hu : ∀ i, |(z i u : ℝ)| * ρ ≤ B)
    (hne : (evaluationMatrix mon z).det ≠ 0) :
    Real.log |((evaluationMatrix mon z).det : ℝ)| ≤
      s * Real.log (s : ℝ) + s * M * Real.log B - (∑ j, (mon j u : ℝ)) * Real.log ρ := by
  have hB0 : 0 < B := by linarith
  have hh := abs_det_le_factorial_mul_column_bounds
    ((evaluationMatrix mon z).map (Int.castRingHom ℝ))
    (fun j => B ^ M / ρ ^ mon j u) (by
      intro i j
      apply (le_div_iff₀ (by positivity)).mpr
      change |(((mon j).prod fun k e => z i k ^ e : ℤ) : ℝ)| * _ ≤ _
      rw [Finsupp.prod_fintype _ _ (by simp)]
      push_cast
      rw [abs_prod, ← Fintype.prod_ite_eq u (fun k => ρ ^ mon j k), ← prod_mul_distrib,
        ← hm j, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum]
      apply prod_le_prod₀ (by intros; split <;> positivity)
      intro k _
      rw [abs_pow]
      split
      · subst k; rw [← mul_pow]; gcongr; exact hu i
      · rw [mul_one]; gcongr; exact hz i k)
  change |((Int.castRingHom ℝ).mapMatrix (evaluationMatrix mon z)).det| ≤ _ at hh
  rw [← RingHom.map_det, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_pow_eq_pow_sum] at hh
  have h := Real.log_le_log (abs_pos.mpr (show ((evaluationMatrix mon z).det : ℝ) ≠ 0
    by exact_mod_cast hne)) hh
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sum] at h
  have hs := Real.log_le_log (by positivity : (0 : ℝ) < s.factorial)
    (by exact_mod_cast Nat.factorial_le_pow s : (s.factorial : ℝ) ≤ s ^ s)
  rw [Real.log_pow] at hs
  linarith

end
end CCDN
