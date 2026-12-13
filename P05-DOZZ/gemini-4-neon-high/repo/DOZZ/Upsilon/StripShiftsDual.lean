/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu
public import DOZZ.Upsilon.StripShifts
public import DOZZ.Upsilon.IntegralBounds
public import DOZZ.Upsilon.IntegralHolomorphy
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! # Dual strip shift from the parameter symmetry of the defining integral -/

@[expose] public section

open Complex MeasureTheory Set

namespace DOZZ.Proofs

private theorem dual_Q {γ : ℝ} (hγ : 0 < γ) : Q (4 / γ) = Q γ := by
  unfold Q; field_simp [hγ.ne']; ring

private theorem dual_log_integrand {γ : ℝ} (hγ : 0 < γ) (z : ℂ) (t : ℝ) :
    upsilonLogIntegrand (4 / γ) z t = upsilonLogIntegrand γ z t := by
  rw [upsilonLogIntegrand, upsilonLogIntegrand, dual_Q hγ,
    show t * (4 / γ) / 4 = t / γ by field_simp [hγ.ne'],
    show t / (4 / γ) = t * γ / 4 by field_simp [hγ.ne'], mul_comm (Real.sinh (t / γ) : ℂ)]

private theorem dual_upsilonLog {γ : ℝ} (hγ : 0 < γ) (z : ℂ) :
    upsilonLog (4 / γ) z = upsilonLog γ z :=
  setIntegral_congr_fun measurableSet_Ioi fun t _ => dual_log_integrand hγ z t

/-- The second strip shift, obtained by exchanging the two hyperbolic factors in the
defining integral and applying the first shift at parameter `4 / γ`. -/
theorem exp_upsilonLog_shift_binv {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {z : ℂ} (hz0 : 0 < z.re) (hzγ : z.re < γ / 2) :
    Complex.exp (upsilonLog γ (z + 2 / γ)) =
      lFun (2 / γ * z) * ((γ / 2 : ℝ) : ℂ) ^ (4 / γ * z - 1) *
        Complex.exp (upsilonLog γ z) := by
  set δ : ℝ := 4 / γ
  have hδ : 0 < δ := by positivity
  have hdiff : DifferentiableOn ℂ (upsilonLog δ) {w | 0 < w.re ∧ w.re < Q δ} := by
    rw [show upsilonLog δ = upsilonLog γ from funext (dual_upsilonLog hγ), dual_Q hγ]
    exact upsilonLog_differentiableOn hγ hγ2
  have hInt : ∀ x : ℝ, 0 < x → x < Q δ → IntegrableOn (upsilonLogIntegrand δ (x : ℂ)) (Ioi 0) :=
    fun x hx0 hxQ => (upsilonLogIntegrand_integrableOn hγ hγ2 x (by simpa using hx0)
      (by simpa [δ, dual_Q hγ] using hxQ)).congr (Filter.Eventually.of_forall fun t => (dual_log_integrand hγ x t).symm)
  have hfwd := exp_upsilonLog_shift_b_of_integrable hδ hdiff hInt hz0
    (by rwa [show (2 : ℝ) / δ = γ / 2 by dsimp [δ]; field_simp [hγ.ne']; ring])
  have hδ2 : δ / 2 = 2 / γ := by dsimp [δ]; field_simp [hγ.ne']; norm_num
  have hδC : (δ : ℂ) = 4 / (γ : ℂ) := by dsimp [δ]; push_cast; rfl
  have hδ2C : (δ : ℂ) / 2 = (2 : ℂ) / (γ : ℂ) := by exact_mod_cast hδ2
  have hpow : ((2 / γ : ℝ) : ℂ) ^ (1 - (4 / γ : ℂ) * z) = ((γ / 2 : ℝ) : ℂ) ^ ((4 / γ : ℂ) * z - 1) := by
    rw [show ((2 / γ : ℝ) : ℂ) = ((γ / 2 : ℝ) : ℂ)⁻¹ by exact_mod_cast (show (2 / γ : ℝ) = (γ / 2)⁻¹ by field_simp [hγ.ne']),
      show 1 - (4 / γ : ℂ) * z = -((4 / γ : ℂ) * z - 1) by ring,
      Complex.inv_cpow_ofReal_nonneg (by positivity : 0 ≤ γ / 2), Complex.cpow_neg, inv_inv]
  rw [hδ2C, hδ2, hδC, hpow, show upsilonLog δ (z + 2 / ↑γ) = upsilonLog γ (z + 2 / ↑γ) from dual_upsilonLog hγ _,
    show upsilonLog δ z = upsilonLog γ z from dual_upsilonLog hγ _] at hfwd
  exact hfwd

end DOZZ.Proofs
