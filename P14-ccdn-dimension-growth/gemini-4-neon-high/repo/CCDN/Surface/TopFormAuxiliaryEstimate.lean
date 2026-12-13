/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.AffineHypersurfaceAuxiliary
import CCDN.AuxiliaryPolynomial.HypersurfaceHeightTransfer

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem hypersurface_badPrime_fractional_height_bound {m r d : ℕ}
    (f : MvPolynomial (Fin (m + 1)) ℤ) (hf : f ≠ 0)
    (hdegree : f.totalDegree = d) (hr : 0 < r) (hd : 0 < d) :
    hypersurfaceBadPrimeFactor f /
        (integerCoefficientHeight f : ℝ) ^ (1 / ((r : ℝ) * d * (d : ℝ) ^ (1 / (r : ℝ)))) ≤
      r * Real.exp (2 * mertensError + 1) * hypersurfaceHeightConstant (m + 1) := by
  set H := (integerCoefficientHeight f : ℝ)
  set q := 1 / ((r : ℝ) * d * (d : ℝ) ^ (1 / (r : ℝ)))
  set K := Real.exp (2 * mertensError + 1) * hypersurfaceHeightConstant (m + 1)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast integerCoefficientHeight_pos f hf
  have hK : 0 ≤ K := mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (hypersurfaceHeightConstant_one_le _))
  have hb : hypersurfaceBadPrimeFactor f ≤ K * (1 + Real.log H / (d : ℝ) ^ 2) := by
    simpa only [hdegree] using hypersurfaceBadPrimeFactor_le_height f H hH (coefficient_abs_le_integerCoefficientHeight f)
  have hratio : (Real.log H + (d : ℝ) ^ 2) / H ^ q ≤ r * (d : ℝ) ^ 2 := by
    simpa only [Real.log_one, zero_add, Real.one_rpow, div_one] using
      hypersurface_logarithmic_height_transfer hr hd (Y := 1) le_rfl hH
  calc _ ≤ (K / (d : ℝ) ^ 2) * ((Real.log H + (d : ℝ) ^ 2) / H ^ q) := by
        have := div_le_div_of_nonneg_right hb (by positivity : 0 ≤ H ^ q)
        convert this using 1; field_simp; ring
    _ ≤ (K / (d : ℝ) ^ 2) * (r * (d : ℝ) ^ 2) := by gcongr
    _ = _ := by dsimp [K]; field_simp

theorem affineAuxiliaryDegreeExpression_le_of_badPrime_ratio (n : ℕ) {d : ℕ}
    (hd : 0 < d) {B L b K : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hratio : b / L ^ (1 / ((n + 1 : ℝ) * d * (d : ℝ) ^ (1 / (n + 1 : ℝ)))) ≤ K) :
    affineAuxiliaryDegreeExpression n d B L b ≤
      (K + 2) * (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) *
        B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set q := 1 / ((n + 1 : ℝ) * d * (d : ℝ) ^ (1 / (n + 1 : ℝ)))
  set Q := B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ)))
  have hQ : 1 ≤ Q := Real.one_le_rpow hB (by positivity)
  have hD : (d : ℝ) ≤ (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) := by
    have : 1 / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simpa using Real.rpow_le_rpow_of_exponent_le hd1 (by linarith : (1 : ℝ) ≤ 4 - 1 / (n + 1 : ℝ))
  have hlog : Real.log B ≤ (d : ℝ) ^ (1 / (n + 1 : ℝ)) * Q := by
    simpa [Q, one_div, div_inv_eq_mul, mul_comm] using
      Real.log_le_rpow_div (by linarith : 0 ≤ B) (by positivity : (0 : ℝ) < 1 / (d : ℝ) ^ (1 / (n + 1 : ℝ)))
  have hmain : (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) *
      min (Real.log L + d * Real.log B + (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * b) * Q / L ^ q ≤
      K * (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * Q := calc
    _ ≤ (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * ((d : ℝ) ^ 2 * b) * Q / L ^ q := by gcongr; exact min_le_right _ _
    _ = ((d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * (d : ℝ) ^ 2) * Q * (b / L ^ q) := by ring
    _ ≤ ((d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * (d : ℝ) ^ 2) * Q * K := by gcongr
    _ = _ := by rw [← rpow_four_sub_eq_mul_sq hd0 n]; ring
  have hfirst : (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log B ≤ (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * Q := calc
    _ ≤ (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * ((d : ℝ) ^ (1 / (n + 1 : ℝ)) * Q) := by gcongr
    _ = d * Q := by rw [← mul_assoc, ← Real.rpow_add hd0, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := by gcongr
  have hsec : (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) ≤ (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * Q :=
    le_mul_of_one_le_right (by positivity) hQ
  unfold affineAuxiliaryDegreeExpression; linarith

end
end CCDN
