/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu
import DOZZ.Upsilon.StripShifts
import DOZZ.Upsilon.StripShiftsDual
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Entire Upsilon shift identities -/

@[expose] public section

open Complex Set Filter Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

private theorem upsilon_shift_extend {U : ℂ → ℂ} (hU : Differentiable ℂ U)
    {s W a : ℝ} (hs : 0 < s) (hW : 0 < W) (hsW : s * W = 1) (ha : 0 < a)
    {p : ℂ → ℂ} (hp : Differentiable ℂ p)
    (hstrip : ∀ z : ℂ, 0 < z.re → z.re < W →
      U (z + (s : ℂ)) = Complex.Gamma ((s : ℂ) * z) * (Complex.Gamma (1 - (s : ℂ) * z))⁻¹ * ((a : ℝ) : ℂ) ^ (p z) * U z) :
    (∀ z : ℂ, z.re < W →
      ((a : ℝ) : ℂ) ^ (-(p z)) * Complex.Gamma (1 - (s : ℂ) * z) * (Complex.Gamma ((s : ℂ) * z))⁻¹ * U (z + (s : ℂ)) = U z) ∧
    (∀ z : ℂ, (∀ n : ℕ, (s : ℂ) * z ≠ -(n : ℂ)) →
      U (z + (s : ℂ)) = lFun ((s : ℂ) * z) * ((a : ℝ) : ℂ) ^ (p z) * U z) := by
  let F (z : ℂ) : ℂ := Complex.Gamma ((s : ℂ) * z) * (Complex.Gamma (1 - (s : ℂ) * z))⁻¹ * ((a : ℝ) : ℂ) ^ (p z)
  let I (z : ℂ) : ℂ := ((a : ℝ) : ℂ) ^ (-(p z)) * Complex.Gamma (1 - (s : ℂ) * z) * (Complex.Gamma ((s : ℂ) * z))⁻¹
  have ha0 : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hcan : ∀ {z : ℂ}, Complex.Gamma ((s : ℂ) * z) ≠ 0 → Complex.Gamma (1 - (s : ℂ) * z) ≠ 0 → I z * F z = 1 := by
    intro z h1 h2
    have hp0 : ((a : ℝ) : ℂ) ^ (p z) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl ha0)
    dsimp [I, F]; rw [Complex.cpow_neg]; field_simp [h1, h2, hp0]
  let o : Set ℂ := {z | 0 < z.re ∧ z.re < W}
  have hoOpen : IsOpen o := (Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt W)
  have hz0 : ((W / 2 : ℝ) : ℂ) ∈ o := ⟨by simp; positivity, by simp; linarith⟩
  have hFdiff : DifferentiableOn ℂ F {z | 0 < z.re} := fun z hz => by
    have hre : 0 < ((s : ℂ) * z).re := by simp [Complex.mul_re]; exact mul_pos hs hz
    have hG : DifferentiableAt ℂ (fun w => Complex.Gamma ((s : ℂ) * w)) z :=
      (Complex.differentiableAt_Gamma _ fun n hn => Complex.Gamma_ne_zero_of_re_pos hre (by rw [hn]; exact Complex.Gamma_neg_nat_eq_zero n)).fun_comp' z (by fun_prop)
    have hGi : DifferentiableAt ℂ (fun w => (Complex.Gamma (1 - (s : ℂ) * w))⁻¹) z :=
      Complex.differentiable_one_div_Gamma.differentiableAt.fun_comp' z (by fun_prop)
    exact ((hG.mul hGi).mul (DifferentiableAt.const_cpow (hp z) (Or.inl ha0))).differentiableWithinAt
  have hIdiff : DifferentiableOn ℂ I {z | z.re < W} := fun z hz => by
    have hre : 0 < (1 - (s : ℂ) * z).re := by
      simp [Complex.mul_re]; nlinarith [mul_lt_mul_of_pos_left hz hs]
    have hG : DifferentiableAt ℂ (fun w => Complex.Gamma (1 - (s : ℂ) * w)) z :=
      (Complex.differentiableAt_Gamma _ fun n hn => Complex.Gamma_ne_zero_of_re_pos hre (by rw [hn]; exact Complex.Gamma_neg_nat_eq_zero n)).fun_comp' z (by fun_prop)
    have hGi : DifferentiableAt ℂ (fun w => (Complex.Gamma ((s : ℂ) * w))⁻¹) z :=
      Complex.differentiable_one_div_Gamma.differentiableAt.fun_comp' z (by fun_prop)
    exact (((DifferentiableAt.const_cpow (hp z).neg (Or.inl ha0)).mul hG).mul hGi).differentiableWithinAt
  have hUshiftDiff : Differentiable ℂ (fun z => U (z + (s : ℂ))) := fun z => (hU _).fun_comp' z (by fun_prop)
  have hright : ∀ z : ℂ, 0 < z.re → U (z + (s : ℂ)) = F z * U z := fun z hz =>
    (hUshiftDiff.differentiableOn.analyticOnNhd (Complex.isOpen_re_gt 0)).eqOn_of_preconnected_of_eventuallyEq
      ((hFdiff.mul hU.differentiableOn).analyticOnNhd (Complex.isOpen_re_gt 0))
      (convex_halfSpace_re_gt 0).isPreconnected hz0.1
      (by filter_upwards [hoOpen.mem_nhds hz0] with w hw; exact hstrip w hw.1 hw.2) hz
  have hleft : ∀ z : ℂ, z.re < W → I z * U (z + (s : ℂ)) = U z := fun z hz =>
    ((hIdiff.mul hUshiftDiff.differentiableOn).analyticOnNhd (Complex.isOpen_re_lt W)).eqOn_of_preconnected_of_eventuallyEq
      (hU.differentiableOn.analyticOnNhd (Complex.isOpen_re_lt W))
      (convex_halfSpace_re_lt W).isPreconnected hz0.2
      (by
        filter_upwards [hoOpen.mem_nhds hz0] with w hw
        have h1 : Complex.Gamma ((s : ℂ) * w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [Complex.mul_re]; exact mul_pos hs hw.1)
        have h2 : Complex.Gamma (1 - (s : ℂ) * w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [Complex.mul_re]; nlinarith [mul_lt_mul_of_pos_left hw.2 hs])
        rw [Pi.mul_apply, hright w hw.1, ← mul_assoc, hcan h1 h2, one_mul]) hz
  refine ⟨hleft, fun z hz => ?_⟩
  by_cases hre : 0 < z.re
  · simpa [F, lFun, div_eq_mul_inv, mul_assoc] using hright z hre
  · have h1 := Complex.Gamma_ne_zero hz
    have h2 : Complex.Gamma (1 - (s : ℂ) * z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
      simp [Complex.mul_re]; nlinarith [le_of_not_gt hre])
    have hc := hcan h1 h2
    have hL := hleft z (lt_of_le_of_lt (le_of_not_gt hre) hW)
    have hres : U (z + (s : ℂ)) = F z * U z := by
      calc U (z + (s : ℂ)) = (F z * I z) * U (z + (s : ℂ)) := by rw [mul_comm (F z), hc, one_mul]
        _ = F z * (I z * U (z + (s : ℂ))) := by ring
        _ = F z * U z := by rw [hL]
    simpa [F, lFun, div_eq_mul_inv, mul_assoc] using hres

private theorem upsilon_shift_b_both {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2) (hU : IsUpsilon γ U) :
    (∀ z : ℂ, z.re < 2 / γ →
      ((γ / 2 : ℝ) : ℂ) ^ (-(1 - (γ : ℂ) * z)) * Complex.Gamma (1 - (γ / 2 : ℂ) * z) *
        (Complex.Gamma ((γ / 2 : ℂ) * z))⁻¹ * U (z + (γ / 2 : ℂ)) = U z) ∧
    (∀ z : ℂ, (∀ n : ℕ, (γ / 2 : ℂ) * z ≠ -(n : ℂ)) →
      U (z + γ / 2) = lFun (γ / 2 * z) * ((γ / 2 : ℝ) : ℂ) ^ (1 - γ * z) * U z) := by
  have hcast : ((γ / 2 : ℝ) : ℂ) = (γ / 2 : ℂ) := by push_cast; ring
  simpa [hcast] using upsilon_shift_extend hU.1 (s := γ / 2) (W := 2 / γ) (a := γ / 2)
    (by positivity) (by positivity) (by field_simp [hγ.ne']) (by positivity)
    (p := fun z => 1 - (γ : ℂ) * z) (by fun_prop) fun z h0 h2 => by
      have hQ : Q γ = 2 / γ + γ / 2 := rfl
      rw [hcast, hU.2 (z + (γ / 2 : ℂ)) (by simp; linarith) (by simp [hQ]; linarith),
        hU.2 z h0 (by linarith), exp_upsilonLog_shift_b hγ hγ2 h0 h2]
      simp [lFun, div_eq_mul_inv, mul_assoc]

/-- Reciprocal form of the first shift. -/
theorem IsUpsilon.shift_b_reciprocal {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) (z : ℂ) (hz : z.re < 2 / γ) :
    ((γ / 2 : ℝ) : ℂ) ^ (-(1 - (γ : ℂ) * z)) *
      Complex.Gamma (1 - (γ / 2 : ℂ) * z) *
      (Complex.Gamma ((γ / 2 : ℂ) * z))⁻¹ * U (z + (γ / 2 : ℂ)) = U z :=
  (upsilon_shift_b_both hγ hγ2 hU).1 z hz

/-- First shift ([KRV, (shiftUpsilon)]), away from the poles of `Γ(γz/2)`. -/
theorem IsUpsilon.shift_b {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2) (hU : IsUpsilon γ U)
    (z : ℂ) (hz : ∀ n : ℕ, (γ / 2 : ℂ) * z ≠ -(n : ℂ)) :
    U (z + γ / 2) = lFun (γ / 2 * z) * ((γ / 2 : ℝ) : ℂ) ^ (1 - γ * z) * U z :=
  (upsilon_shift_b_both hγ hγ2 hU).2 z hz

/-- Second shift ([KRV, (shiftUpsilon)]), away from the poles of `Γ(2z/γ)`. -/
theorem IsUpsilon.shift_binv {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2) (hU : IsUpsilon γ U)
    (z : ℂ) (hz : ∀ n : ℕ, (2 / γ : ℂ) * z ≠ -(n : ℂ)) :
    U (z + 2 / γ) = lFun (2 / γ * z) * ((γ / 2 : ℝ) : ℂ) ^ (4 / γ * z - 1) * U z := by
  have hcast : ((2 / γ : ℝ) : ℂ) = (2 / γ : ℂ) := by push_cast; ring
  have h := (upsilon_shift_extend hU.1 (s := 2 / γ) (W := γ / 2) (a := γ / 2)
    (by positivity) (by positivity) (by field_simp [hγ.ne']) (by positivity)
    (p := fun z => 4 / (γ : ℂ) * z - 1) (by fun_prop) fun z h0 h2 => by
      have hQ : Q γ = 2 / γ + γ / 2 := rfl
      rw [hcast, hU.2 (z + (2 / γ : ℂ)) (by rw [Complex.add_re, ← hcast, Complex.ofReal_re]; linarith [div_pos two_pos hγ])
          (by rw [Complex.add_re, ← hcast, Complex.ofReal_re]; linarith),
        hU.2 z h0 (by linarith [div_pos two_pos hγ]), exp_upsilonLog_shift_binv hγ hγ2 h0 h2]
      simp [lFun, div_eq_mul_inv, mul_assoc]).2 z (by rwa [hcast])
  simpa [hcast] using h

end DOZZ.Proofs
