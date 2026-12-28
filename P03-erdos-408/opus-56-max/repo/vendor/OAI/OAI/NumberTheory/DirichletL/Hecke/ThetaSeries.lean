module

public import OAI.NumberTheory.DirichletL.Hecke.Theta
public import OAI.NumberTheory.DirichletL.LatticeSummability

public section

namespace OAI

open Set

namespace SevenEighths.HeckeTheta

open EisensteinTheta LatticeSummability

section
variable {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ)

@[simp] theorem periodicCoeff_zero :
    periodicCoeff w (0, 0) = w (0, 0) := by
  simp [periodicCoeff, residueEquiv, regroup, Int.divModEquiv, Int.natMod]

theorem norm_periodicCoeff_le
    (n) : ‖periodicCoeff w n‖ ≤ ∑ a, ‖w a‖ := by
  unfold periodicCoeff
  exact Finset.single_le_sum (fun a _ => norm_nonneg (w a)) (Finset.mem_univ _)

end

private theorem normForm_coordinates_eq_zero (n : ℤ × ℤ) :
    normForm n.1 n.2 = 0 ↔ n = (0, 0) := by
  rw [normForm_eq_zero_iff]
  simp only [Int.cast_eq_zero, Prod.ext_iff]

variable {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) {s : ℂ} (hs : 1 < s.re)
include hs

theorem completed_hasSum :
    HasSum (fun n => Real.pi ^ (-s) * Complex.Gamma s *
      periodicCoeff w n / normForm n.1 n.2 ^ s) (completed w s) := by
  have h := hasSum_mellin_pi_mul₀
    (a := periodicCoeff w) (p := fun n => normForm n.1 n.2)
    (F := fun t => (pair w).f t - (pair w).f₀)
    (fun _ => normForm_nonneg _ _) (by linarith)
    (fun _ ht => by
        rw [pair_f₀]
        convert (theta_hasSum w ht).sub (hasSum_ite_eq (0, 0) (w (0, 0))) using 1
        funext n
        simp only [normForm_coordinates_eq_zero]
        by_cases hn : n = (0, 0)
        · subst n
          simp [normForm]
        grind) (by
        apply Summable.of_nonneg_of_le (fun n => div_nonneg (norm_nonneg _)
          (Real.rpow_nonneg (normForm_nonneg _ _) _)) _
          ((show Summable (fun n : ℤ × ℤ => 1 / normForm n.1 n.2 ^ s.re) by
              simpa only [Real.rpow_neg (normForm_nonneg _ _), one_div] using
                show Summable (fun n : ℤ × ℤ => normForm n.1 n.2 ^ (-s.re)) by
                    apply Summable.of_nonneg_of_le
                      (fun n => Real.rpow_nonneg (normForm_nonneg _ _) _) _ ((show Summable (fun n : ℤ × ℤ => ‖n‖ ^ (-(2 * s.re))) by
                          have hk : 2 < 2 * s.re := (by linarith)
                          have h := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr
                            (EisensteinSeries.summable_one_div_norm_rpow hk)
                          have hn (n : ℤ) : (n.natAbs : ℝ) = ‖n‖ := by
                            exact congrArg (fun x : NNReal => (x : ℝ)) (NNReal.natCast_natAbs n)
                          simpa only [finTwoArrowEquiv_symm_apply, Function.comp_def,
                            EisensteinSeries.norm_eq_max_natAbs, Matrix.cons_val_zero,
                            Matrix.cons_val_one, Prod.norm_def, Nat.cast_max, hn] using h).mul_left
                            ((1 / 2 : ℝ) ^ (-s.re)))
                    intro n
                    by_cases hn : n = 0
                    · subst n
                      simp [normForm, Real.zero_rpow (by linarith : -s.re ≠ 0),
                        Real.zero_rpow (by linarith : -(2 * s.re) ≠ 0)]
                    · calc
                        _ ≤ _ :=
                          Real.rpow_le_rpow_of_nonpos (by positivity) (show (1 / 2 : ℝ) * ‖n‖ ^ 2 ≤ normForm n.1 n.2 by
                              rw [Prod.norm_def, ← Int.norm_cast_real, ← Int.norm_cast_real, Real.norm_eq_abs,
                                Real.norm_eq_abs]
                              unfold normForm
                              rcases le_total |(n.1 : ℝ)| |(n.2 : ℝ)| with h | h
                              · rw [max_eq_right h, sq_abs]
                                nlinarith
                              · rw [max_eq_left h, sq_abs]
                                nlinarith)
                            (by linarith)
                        _ = _ := by
                          rw [Real.mul_rpow (by norm_num) (sq_nonneg _)]
                          congr 1
                          rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
                          congr 1
                          ring).mul_left (∑ a, ‖w a‖))
        intro n
        simpa only [mul_one_div] using
          div_le_div_of_nonneg_right ((norm_periodicCoeff_le w) n) (Real.rpow_nonneg (normForm_nonneg _ _) _))
  rwa [(pair_hasMellin w hs).2] at h

theorem latticeL_hasSum :
    HasSum (fun n => periodicCoeff w n / normForm n.1 n.2 ^ s)
      (latticeL w s) := by
  have hΓ := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hpow : (Real.pi : ℂ) ^ s ≠ 0 := by simp
  change HasSum _ (Real.pi ^ s * (Complex.Gamma s)⁻¹ * completed w s)
  convert (completed_hasSum w hs).mul_left (Real.pi ^ s * (Complex.Gamma s)⁻¹) using 1
  funext n
  rw [Complex.cpow_neg]
  field_simp
