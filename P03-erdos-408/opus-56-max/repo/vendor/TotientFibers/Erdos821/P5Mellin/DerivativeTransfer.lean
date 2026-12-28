module

public import Erdos821.Blueprint.Analytic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace Erdos821.P5Mellin

open Erdos821.Blueprint.Analytic

noncomputable section

def coordinateEval : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

section
variable (hi : ℝ) (bounds : ℕ → ℝ) (n : ℕ)

def expCompDerivativeConstant  :=
  ∑ c : OrderedFinpartition n, bounds c.length * max 1 hi ^ n

def piExpCompDerivativeConstant  :=
  expCompDerivativeConstant hi bounds n * ‖coordinateEval‖ ^ n

end

variable (x C lo hi : ℝ) (bounds : ℕ → ℝ) (Ψ : ℝ → ℂ) (hC : 0 < C) (hbounds : ∀ j, 0 ≤ bounds j) (hcut : CutoffBound x C lo hi Ψ bounds) (hL : 1 ≤ L x)
include lo hC hbounds hcut hL

theorem exp_comp_iteratedDeriv_bound :
    ∀ n r, ‖iteratedDeriv n (fun u => Ψ (Real.exp u)) r‖ ≤
      expCompDerivativeConstant hi bounds n * L x ^ (C * (n + 1)) := by
  intro n r
  let H : ℝ := max 1 hi
  have hH1 := le_max_left 1 hi
  have hHhi : hi ≤ H := le_max_right 1 hi
  have hΨtsupport : tsupport Ψ ⊆ Set.Icc lo hi := by
    exact closure_minimal hcut.2.1 isClosed_Icc
  have hformula := iteratedDeriv_scomp_eq_sum_orderedFinpartition
    (g := Ψ) (f := Real.exp) (x := r) (i := n)
    hcut.1.contDiffAt Real.contDiff_exp.contDiffAt (by simp)
  change ‖iteratedDeriv n (Ψ ∘ Real.exp) r‖ ≤ _
  rw [hformula]
  calc
    _ ≤ _ := by
      calc
        _ ≤ _ := norm_sum_le _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro c hc
          have hExpDeriv (k : ℕ) : iteratedDeriv k Real.exp r = Real.exp r := by
            simpa using congrFun (iteratedDeriv_exp_const_mul k 1) r
          by_cases hzero : iteratedDeriv c.length Ψ (Real.exp r) = 0
          · simpa [hzero] using show 0 ≤ bounds c.length * H ^ n * L x ^ (C * (n + 1)) from mul_nonneg (mul_nonneg (hbounds c.length)
                  (pow_nonneg (le_trans (by norm_num) hH1) _))
                  (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hL).le _)
          · calc
              _ = _ := norm_smul _ _
              _ ≤ _ :=
                mul_le_mul (by
                    rw [show ∏ j : Fin c.length, iteratedDeriv (c.partSize j) Real.exp r =
                      Real.exp r ^ c.length by simp [hExpDeriv], Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.exp_pos r).le _)]
                    calc
                      _ ≤ _ :=
                        pow_le_pow_left₀ (Real.exp_pos r).le (show Real.exp r ≤ H by
                            by_contra hnot
                            have hts : Real.exp r ∈ tsupport Ψ :=
                              (support_iteratedFDeriv_subset c.length) (Function.mem_support.mpr (by
                                  intro hfd
                                  apply hzero
                                  apply norm_eq_zero.mp
                                  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hfd]
                                  simp))
                            grind) _
                      _ ≤ _ := by
                        apply pow_le_pow_right₀ hH1
                        exact OrderedFinpartition.length_le c) (hcut.2.2 c.length (Real.exp r)) (norm_nonneg _)
                  (pow_nonneg (le_trans (by norm_num) hH1) _)
              _ ≤ _ :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (show L x ^ (C * (c.length + 1)) ≤ L x ^ (C * (n + 1)) by
                      apply Real.rpow_le_rpow_of_exponent_le hL
                      have hlen : c.length ≤ (n : ℝ) := by
                        exact_mod_cast OrderedFinpartition.length_le c
                      nlinarith) (hbounds c.length))
                  (pow_nonneg (le_trans (by norm_num) hH1) _)
              _ = _ := by ring
    _ = _ := by
      simp only [expCompDerivativeConstant, H]
      rw [Finset.sum_mul]

theorem pi_exp_comp_iteratedFDeriv_bound :
    ∀ j y, ‖iteratedFDeriv ℝ j
        ((Ψ ∘ Real.exp) ∘ coordinateEval) y‖ ≤
      piExpCompDerivativeConstant hi bounds j * L x ^ (C * (j + 1)) := by
  intro j y
  have hcomp := coordinateEval.iteratedFDeriv_comp_right
    (hcut.1.comp Real.contDiff_exp) y (i := j) (by simp)
  calc
    _ = ‖(iteratedFDeriv ℝ j (Ψ ∘ Real.exp) (coordinateEval y)).compContinuousLinearMap
          (fun _ => coordinateEval)‖ := by grind
    _ ≤ _ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedDeriv j (Ψ ∘ Real.exp) (coordinateEval y)‖ *
          ‖coordinateEval‖ ^ j := by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    _ ≤ _ :=
        mul_le_mul_of_nonneg_right (exp_comp_iteratedDeriv_bound x C lo hi bounds Ψ hC hbounds hcut hL j
              (coordinateEval y)) (pow_nonneg (norm_nonneg _) _)
    _ = _ := by
        simp only [piExpCompDerivativeConstant]
        ring
