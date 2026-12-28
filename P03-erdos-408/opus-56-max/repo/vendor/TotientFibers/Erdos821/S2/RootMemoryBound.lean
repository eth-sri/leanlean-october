module

public import Erdos821.S2.MemoryIdentity
public import Erdos821.S2.FourierClosure
public import Erdos821.P3Adj.Weight

/-! The baseline and Fourier closure transfer a uniform memory bound to closed paths. -/

public section

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

theorem bigBaseline_norm_le_one (F) (P) (n)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ baselinePrime F n p.val) :
    ‖(bigBaseline F P n : ℂ)‖ ≤ 1 := by
  have h1 : bigBaseline F P n ≤ 1 := by
    rw [bigBaseline_eq_subtypes]
    apply Finset.prod_le_one₀
    · intro g _
      exact Finset.prod_nonneg (fun p _ => hb g p)
    · intro g _
      apply Finset.prod_le_one₀
      · intro p _
        grind
      · intro p _
        unfold baselinePrime
        exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p.val)) (Finset.sum_nonneg (fun i _ => (Erdos821.P3Adj.eta_pos F n i).le)))
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ bigBaseline F P n by
      rw [bigBaseline_eq_subtypes]
      apply Finset.prod_nonneg
      intro g _
      exact Finset.prod_nonneg (fun p _ => hb g p))] using h1

theorem closedResidueExpression_norm_le_memory_bound
    {F } {P } {J m : ℕ} (A : Model F P J m)
    (n) (rho C)
    (hId : ∀ theta, residueExpression A n theta =
      (bigBaseline F P n : ℂ) * distinctMemoryExpression A n rho theta)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ baselinePrime F n p.val)
    (hMem : ∀ theta : ℝ, ‖distinctMemoryExpression A n rho theta‖ ≤ C) :
    ‖closedResidueExpression A n‖ ≤ C := by
  rw [← show ∫ theta : ℝ in (0 : ℝ)..1, residueExpression A n theta = closedResidueExpression A n by
      unfold residueExpression
      rw [intervalIntegral.integral_finsetSum]
      · unfold closedResidueExpression
        apply Finset.sum_congr rfl
        intro Q _
        by_cases hq : Q.Valid
        · simp only [hq, ite_true, Q.integral_weight]
          by_cases hc : Q.offset (Fin.last n) = 0 <;>
            simp [closedPathCoefficient, hq, hc, ResiduePath.Weight]
        · simp [hq, closedPathCoefficient]
      · intro Q _
        by_cases hq : Q.Valid
        · simp only [hq, ite_true]
          exact Q.weight_continuous.intervalIntegrable 0 1
        · simp only [hq, ite_false]
          exact intervalIntegrable_const]
  simpa  using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := 1) (C := C) (f := residueExpression A n)
        (fun theta _ => by
          rw [hId theta, norm_mul]
          exact (mul_le_mul (bigBaseline_norm_le_one F P n hb) (hMem theta)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul C))
