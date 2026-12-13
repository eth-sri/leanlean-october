/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.HypersurfaceLocalDeterminant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace CCDN
noncomputable section

theorem local_exponent_separated_lower_bound (m s e : ℕ) (hm : 0 < m)
    {μ : ℕ} (hμ : 0 < μ)
    (hcutoff : ∀ K : ℕ, s * K ≤ e + μ * (m + K).choose (m + 1)) :
    ((m.factorial : ℝ) / μ) ^ (1 / (m : ℝ)) * m / (m + 1) *
      (s : ℝ) ^ (1 + 1 / (m : ℝ)) - (m + 1 : ℝ) * s ≤
        e := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hμ0 : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hfac1 : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast Nat.factorial_pos (m + 1)
  have hE0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  let R := ((m.factorial : ℝ) * s / μ) ^ (1 / (m : ℝ))
  have hR0 : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have hR : (μ : ℝ) * R ^ m = (m.factorial : ℝ) * s := by
    dsimp only [R]; rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hm.ne']; field_simp
  have hmain : (s : ℝ) * R * m / (m + 1) ≤ e + (m + 1 : ℝ) * s := by
    by_cases hRm : (m : ℝ) ≤ R
    · let K : ℕ := ⌊R⌋₊ - m
      have hK : (K : ℝ) = (⌊R⌋₊ : ℝ) - m := Nat.cast_sub ((Nat.le_floor_iff hR0).mpr hRm)
      have hupper : (m : ℝ) + K ≤ R := by linarith [Nat.floor_le hR0]
      have hlower : R - m - 1 ≤ (K : ℝ) := by linarith [Nat.lt_floor_add_one R]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hcutR : (s : ℝ) * K ≤ e + (μ : ℝ) * ((n + 1 + K).choose (n + 2) : ℝ) := by exact_mod_cast hcutoff K
      have hb' := (Nat.choose_le_pow_div (α := ℝ) (n + 2) (n + 1 + K)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using hupper) (n + 2)) hfac1.le)
      have hfacEq : ((n + 2).factorial : ℝ) = (((n + 1 : ℕ) : ℝ) + 1) * (n + 1).factorial := by
        rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hp : (μ : ℝ) * (R ^ (n + 2) / (n + 2).factorial) = (s : ℝ) * R / ((n + 1 : ℕ) + 1 : ℝ) := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, show (μ : ℝ) * (R ^ (n + 1) * R / (n + 2).factorial) =
          ((μ : ℝ) * R ^ (n + 1)) * R / (n + 2).factorial by ring, hR]
        exact (div_eq_div_iff hfac1.ne' hm1.ne').mpr (by rw [hfacEq]; ring)
      have hpen := mul_le_mul_of_nonneg_left hb' hμ0.le; rw [hp] at hpen
      have hmain' := (le_div_iff₀ hm1).mp (show (s : ℝ) * K - e ≤ (s : ℝ) * R / ((n + 1 : ℕ) + 1 : ℝ) by linarith)
      exact (div_le_iff₀ hm1).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlower hs0])
    · exact (div_le_iff₀ hm1).mpr (by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hRm) hs0, mul_nonneg hs0 hR0])
  have hsplit : R = ((m.factorial : ℝ) / μ) ^ (1 / (m : ℝ)) * (s : ℝ) ^ (1 / (m : ℝ)) := by
    dsimp only [R]; rw [show (m.factorial : ℝ) * s / μ = ((m.factorial : ℝ) / μ) * s by ring, Real.mul_rpow (by positivity) hs0]
  rw [hsplit] at hmain
  rw [Real.rpow_add' hs0 (by positivity), Real.rpow_one]
  convert sub_le_iff_le_add.mpr hmain using 1; ring

lemma hypersurfaceMultiplicityExponent_cutoff_pos (m s K : ℕ) (hm : 0 < m)
    {μ : ℕ} (hμ : 0 < μ) :
    s * K ≤ hypersurfaceMultiplicityExponent m μ s + μ * (m + K).choose (m + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact hypersurfaceMultiplicityExponent_cutoff n s K hμ

theorem hypersurfaceMultiplicityExponent_lower_bound (m s : ℕ) (hm : 0 < m)
    {μ : ℕ} (hμ : 0 < μ) :
    ((m.factorial : ℝ) / μ) ^ (1 / (m : ℝ)) * m / (m + 1) *
      (s : ℝ) ^ (1 + 1 / (m : ℝ)) - (m + 1 : ℝ) * s ≤
        hypersurfaceMultiplicityExponent m μ s :=
  local_exponent_separated_lower_bound m s _ hm hμ (fun K => hypersurfaceMultiplicityExponent_cutoff_pos m s K hm hμ)

end
end CCDN
