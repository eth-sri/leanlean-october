/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ScaledHomogenization
public import CCDN.AuxiliaryPolynomial.AbsoluteAuxiliary
public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeFactor
import CCDN.AuxiliaryPolynomial.HypersurfaceHeightTransfer
import CCDN.AuxiliaryPolynomial.PrimeScaledAffineAuxiliary
import CCDN.Height.ScaledHypersurfaceHeight

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma affine_scaling_box_power {r d : ℕ} (hr : 0 < r) (hd : 0 < d)
    {B A p : ℝ} (hB : 1 ≤ B) (hA : 1 ≤ A) (hp : 0 < p) (hBp : B / A ≤ p) :
    B ^ (((r : ℝ) + 1) / ((r : ℝ) * (d : ℝ) ^ (1 / (r : ℝ)))) /
        p ^ (1 / ((r : ℝ) * (d : ℝ) ^ (1 / (r : ℝ)))) ≤
      A * B ^ (1 / (d : ℝ) ^ (1 / (r : ℝ))) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hroot : (1 : ℝ) ≤ (d : ℝ) ^ (1 / (r : ℝ)) := Real.one_le_rpow hd1 (by positivity)
  let β := 1 / ((r : ℝ) * (d : ℝ) ^ (1 / (r : ℝ)))
  have hβ1 : β ≤ 1 := (div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le hr1 hroot)
  have hBA : B / p ≤ A := (div_le_iff₀ hp).mpr (by have := (div_le_iff₀ (by linarith : 0 < A)).mp hBp; linarith)
  have hpow : (B / p) ^ β ≤ A :=
    (Real.rpow_le_rpow (by positivity) hBA (by dsimp [β]; positivity)).trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA hβ1)
  have he : ((r : ℝ) + 1) / ((r : ℝ) * (d : ℝ) ^ (1 / (r : ℝ))) = 1 / (d : ℝ) ^ (1 / (r : ℝ)) + β := by
    dsimp [β]; field_simp
  calc _ = B ^ (1 / (d : ℝ) ^ (1 / (r : ℝ))) * (B / p) ^ β := by
        rw [he, Real.rpow_add (by linarith), Real.div_rpow (by linarith) hp.le]; ring
    _ ≤ B ^ (1 / (d : ℝ) ^ (1 / (r : ℝ))) * A := by gcongr
    _ = _ := mul_comm _ _

lemma scaled_height_rpow {r d : ℕ} (hr : 0 < r) (hd : 0 < d)
    {p L : ℝ} (hp : 0 < p) (hL : 0 < L) :
    (p ^ d * L) ^ (1 / ((r : ℝ) * d * (d : ℝ) ^ (1 / (r : ℝ)))) =
      p ^ (1 / ((r : ℝ) * (d : ℝ) ^ (1 / (r : ℝ)))) *
        L ^ (1 / ((r : ℝ) * d * (d : ℝ) ^ (1 / (r : ℝ)))) := by
  have : (0 : ℝ) < r := by exact_mod_cast hr
  have : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Real.mul_rpow (by positivity) hL.le, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]; congr 2; field_simp

def affineHeightTransferConstant (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * Real.exp (2 * mertensError + 1) * hypersurfaceHeightConstant (n + 3)

def affineLogarithmicAuxiliaryBound (n d : ℕ) (A B L : ℝ) : ℝ :=
  hypersurfaceAbsoluteAuxiliaryConstant n *
    (affineHeightTransferConstant n * A * (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) *
        (Real.log L + d * Real.log B + (d : ℝ) ^ 2) *
        B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) /
          L ^ (1 / ((n + 1 : ℝ) * d * (d : ℝ) ^ (1 / (n + 1 : ℝ)))) +
      (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log B + (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)))

theorem scaled_hypersurface_auxiliary_bound {n : ℕ}
    (f : MvPolynomial (Fin (n + 2)) ℤ) (hf : f ≠ 0) (hd : 0 < f.totalDegree)
    {p : ℤ} (hp : 1 ≤ p) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hpB : (p : ℝ) ≤ B) (hBp : B / A ≤ p) :
    hypersurfaceAuxiliaryDegreeBound n f.totalDegree B
        (hypersurfaceBadPrimeFactor (scaledHomogenize f.totalDegree p f))
        (integerCoefficientHeight (scaledHomogenize f.totalDegree p f) : ℝ) ≤
      affineLogarithmicAuxiliaryBound n f.totalDegree A B
        (integerCoefficientHeight (homogeneousComponent f.totalDegree f) : ℝ) := by
  let d := f.totalDegree
  let F := scaledHomogenize d p f
  let L := (integerCoefficientHeight (homogeneousComponent d f) : ℝ)
  let H := (integerCoefficientHeight F : ℝ)
  let Y := (p : ℝ) ^ d * L
  let α := (n + 2 : ℝ) / ((n + 1 : ℝ) * (d : ℝ) ^ (1 / (n + 1 : ℝ)))
  let β := 1 / ((n + 1 : ℝ) * (d : ℝ) ^ (1 / (n + 1 : ℝ)))
  let q := 1 / ((n + 1 : ℝ) * d * (d : ℝ) ^ (1 / (n + 1 : ℝ)))
  let K := affineHeightTransferConstant n
  let T := Real.log L + d * Real.log B + (d : ℝ) ^ 2
  have hd0 : (0 : ℝ) < d := by dsimp [d]; exact_mod_cast hd
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ L := leading_height_one_le f hf
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hL
  have hF0 : F ≠ 0 := scaledHomogenize_ne_zero d (by omega) hf
  have hK : 0 ≤ K := mul_nonneg (by positivity) (zero_le_one.trans (hypersurfaceHeightConstant_one_le _))
  have hYpow : Y ^ q = (p : ℝ) ^ β * L ^ q := by
    simpa only [Nat.cast_add, Nat.cast_one] using scaled_height_rpow (r := n + 1) (by omega) hd (by linarith) (by linarith)
  have htr := hypersurface_badPrime_height_transfer F hF0
    ((scaledHomogenize_homogeneous p f le_rfl).totalDegree hF0) hd hY (scaledHomogenize_leading_height_lower f hp)
  rw [hYpow] at htr
  have hnum : Real.log Y + (d : ℝ) ^ 2 ≤ T := by
    dsimp only [Y, T]; rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hpB) hd0.le]
  have hpow : B ^ α / (p : ℝ) ^ β ≤ A * B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) := by
    simpa only [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = n + 2 by ring] using
      affine_scaling_box_power (r := n + 1) (by omega) hd hB hA (by linarith) hBp
  have hlogL := Real.log_nonneg hL; have hlogY := Real.log_nonneg hY
  have hmain : (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * hypersurfaceBadPrimeFactor F * B ^ α / H ^ q ≤
      K * A * (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * T * B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) / L ^ q := calc
    _ ≤ K * (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * (Real.log Y + (d : ℝ) ^ 2) * B ^ α / ((p : ℝ) ^ β * L ^ q) := by
        convert mul_le_mul_of_nonneg_right htr (by positivity : 0 ≤ B ^ α) using 1 <;>
          dsimp only [d, H, q, K, affineHeightTransferConstant] <;> ring
    _ = K * (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * ((Real.log Y + (d : ℝ) ^ 2) / L ^ q) * (B ^ α / (p : ℝ) ^ β) := by ring
    _ ≤ K * (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * (T / L ^ q) * (A * B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ)))) := by
        have hT : 0 ≤ T := by have := Real.log_nonneg hB; dsimp [T]; positivity
        gcongr
    _ = _ := by ring
  unfold hypersurfaceAuxiliaryDegreeBound auxDegreeBound auxMainTerm affineLogarithmicAuxiliaryBound
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hmain le_rfl) le_rfl) (hypersurfaceAbsoluteAuxiliaryConstant_pos n).le

end
end CCDN
