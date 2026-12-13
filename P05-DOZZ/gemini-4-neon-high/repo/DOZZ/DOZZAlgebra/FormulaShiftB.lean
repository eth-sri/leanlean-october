/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu
import DOZZ.DOZZAlgebra.GenericLocus
import DOZZ.Upsilon.FullShifts
import DOZZ.Upsilon.StripIdentities
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The first DOZZ formula shift on its finite generic locus -/

@[expose] public section

open Complex Filter Set Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

/-- The DOZZ formula shift by `γ/2`, proved directly on a codiscrete finite locus. -/
theorem dozzFormula_shift_b {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2) {μ : ℝ} (hμ : 0 < μ)
    (hU : IsUpsilon γ U) (α₂ α₃ : ℂ) :
    ∀ᶠ α₁ in codiscrete ℂ,
      dozzFormula γ μ U (α₁ + γ / 2) α₂ α₃ =
        -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) α₁ α₂ α₃ *
          dozzFormula γ μ U (α₁ - γ / 2) α₂ α₃ := by
  let b : ℂ := (γ : ℂ) / 2
  let k : ℂ → ℂ := fun z => lFun (b * z) * b ^ (1 - (γ : ℂ) * z)
  let Tc : ℂ := ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ)
  let q : ℂ := b ^ 2
  have hbR : 0 < γ / 2 := by positivity
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hb : b ≠ 0 := div_ne_zero hγc (by norm_num)
  have hbCast : b = ((γ / 2 : ℝ) : ℂ) := by dsimp [b]; push_cast; ring
  have hTc : Tc ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos (dozzBase_pos hγ hγ2 hμ) (Real.rpow_pos_of_pos hbR _)).ne'
  have hqR : 0 < γ ^ 2 / 4 := by positivity
  have hqeq : q = ((γ ^ 2 / 4 : ℝ) : ℂ) := by dsimp [q, b]; push_cast; ring
  have hqne : q ≠ 0 := by rw [hqeq]; exact Complex.ofReal_ne_zero.mpr hqR.ne'
  have hΓq : Complex.Gamma q ≠ 0 := by rw [hqeq, Complex.Gamma_ofReal]; exact_mod_cast (Real.Gamma_pos_of_pos hqR).ne'
  have hq1 : γ ^ 2 / 4 < 1 := by nlinarith
  have hΓnegq : Complex.Gamma (-q) ≠ 0 := fun h0 =>
    Complex.Gamma_ne_zero_of_re_pos (s := 1 - q)
      (by rw [hqeq, Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith)
      (by rw [show (1 - q : ℂ) = -q + 1 by ring, Complex.Gamma_add_one (-q) (neg_ne_zero.mpr hqne), h0, mul_zero])
  have hbaseId : Tc * b ^ ((γ * Q γ : ℝ) : ℂ) * (-(lFun (-q)) / (Real.pi * μ)) = 1 := by
    have hsum : ((2 - γ ^ 2 / 2 : ℝ) : ℂ) + ((γ * Q γ : ℝ) : ℂ) = 4 := by
      exact_mod_cast (show 2 - γ ^ 2 / 2 + γ * Q γ = 4 by unfold Q; field_simp [hγ.ne']; ring)
    have hTcEq : Tc = (Real.pi * μ : ℂ) * lFun q * b ^ ((2 - γ ^ 2 / 2 : ℝ) : ℂ) := by
      have hLq : lFun q = ((Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4) : ℝ) : ℂ) := by
        rw [show q = (γ : ℂ) ^ 2 / 4 by dsimp [q, b]; ring, lFun_gammaSq_real]
      dsimp [Tc, dozzBase]
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hbR.le, ← hbCast, lFun_gammaSq_real, hLq, Complex.ofReal_re]
      push_cast; ring
    rw [hTcEq, show (Real.pi * μ : ℂ) * lFun q * b ^ ((2 - γ ^ 2 / 2 : ℝ) : ℂ) * b ^ ((γ * Q γ : ℝ) : ℂ) =
      (Real.pi * μ : ℂ) * lFun q * (b ^ ((2 - γ ^ 2 / 2 : ℝ) : ℂ) * b ^ ((γ * Q γ : ℝ) : ℂ)) by ring,
      ← Complex.cpow_add _ _ hb, hsum, Complex.cpow_ofNat,
      show b ^ 4 = q ^ 2 by dsimp [q]; ring]
    have hLp := lFun_mul_neg hqne hΓq hΓnegq
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    have hLp' : lFun q * lFun (-q) * q ^ 2 = -1 := by
      rw [hLp]; field_simp [hqne]
    field_simp [hpi, hμc]
    linear_combination -hLp'
  have hhalfb : b / 2 ≠ 0 := div_ne_zero hb (by norm_num)
  have hnhalfb : -b / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) (by norm_num)
  refine dozzFormula_shift_of_step hγ hU (s := b) (k := k) α₂ α₃ ?_ ?_
  · filter_upwards
      [eventually_affine_ne_neg_nat (c := b) (d := 0) hb,
       eventually_affine_ne_neg_nat (c := b) (d := -b ^ 2) hb,
       eventually_affine_ne_neg_nat (c := b / 2) (d := b * ((α₂ + α₃ - b - 2 * Q γ) / 2)) hhalfb,
       eventually_affine_ne_neg_nat (c := -b / 2) (d := b * ((α₂ + α₃ - b) / 2)) hnhalfb,
       eventually_affine_ne_neg_nat (c := b / 2) (d := b * ((-α₂ + α₃ - b) / 2)) hhalfb,
       eventually_affine_ne_neg_nat (c := b / 2) (d := b * ((α₂ - α₃ - b) / 2)) hhalfb]
      with α hA hAm h0 h1 h2 h3
    have sh := fun z hz => show U (z + b) = k z * U z by
      simpa [k, hbCast] using IsUpsilon.shift_b hγ hγ2 hU z hz
    have hUα := sh α (by simpa using hA)
    have hUαm := sh (α - b) fun n hn => hAm n (by linear_combination hn)
    rw [show α - b + b = α by ring] at hUαm
    refine ⟨by rw [hUα, hUαm]; ring, ?_, ?_, ?_, ?_⟩
    · rw [show (α + b + α₂ + α₃ - 2 * Q γ) / 2 = (α - b + α₂ + α₃ - 2 * Q γ) / 2 + b by ring]
      exact sh _ fun n hn => h0 n (by linear_combination hn)
    · rw [show (α - b + α₂ + α₃) / 2 - (α - b) = (α + b + α₂ + α₃) / 2 - (α + b) + b by ring]
      exact sh _ fun n hn => h1 n (by linear_combination hn)
    · rw [show (α + b + α₂ + α₃) / 2 - α₂ = (α - b + α₂ + α₃) / 2 - α₂ + b by ring]
      exact sh _ fun n hn => h2 n (by linear_combination hn)
    · rw [show (α + b + α₂ + α₃) / 2 - α₃ = (α - b + α₂ + α₃) / 2 - α₃ + b by ring]
      exact sh _ fun n hn => h3 n (by linear_combination hn)
  · filter_upwards
      [eventually_affine_lFun_ne_zero (c := b / 2) (d := b * ((α₂ + α₃ - b - 2 * Q γ) / 2)) hhalfb,
       eventually_affine_lFun_ne_zero (c := b / 2) (d := b * ((-α₂ + α₃ - b) / 2)) hhalfb,
       eventually_affine_lFun_ne_zero (c := b / 2) (d := b * ((α₂ - α₃ - b) / 2)) hhalfb]
      with α hl0 hl2 hl3
    have hL0 : lFun (b * ((α - b + α₂ + α₃ - 2 * Q γ) / 2)) ≠ 0 := by convert hl0 using 2; ring
    have hL2 : lFun (b * ((α - b + α₂ + α₃) / 2 - α₂)) ≠ 0 := by convert hl2 using 2; ring
    have hL3 : lFun (b * ((α - b + α₂ + α₃) / 2 - α₃)) ≠ 0 := by convert hl3 using 2; ring
    have hpow : Tc ^ ((2 * Q γ - (α + b + α₂ + α₃)) / γ) = Tc ^ ((2 * Q γ - (α - b + α₂ + α₃)) / γ) / Tc := by
      rw [show (2 * Q γ - (α + b + α₂ + α₃)) / (γ : ℂ) = (2 * Q γ - (α - b + α₂ + α₃)) / (γ : ℂ) - 1 by
        dsimp [b]; field_simp [hγc]; ring, Complex.cpow_sub _ _ hTc, Complex.cpow_one]
    have hExp : (1 - (γ : ℂ) * α) + (1 - (γ : ℂ) * (α - b)) + (1 - (γ : ℂ) * ((α + b + α₂ + α₃) / 2 - (α + b))) =
        ((1 - (γ : ℂ) * ((α - b + α₂ + α₃ - 2 * Q γ) / 2)) + (1 - (γ : ℂ) * ((α - b + α₂ + α₃) / 2 - α₂)) +
          (1 - (γ : ℂ) * ((α - b + α₂ + α₃) / 2 - α₃))) - ((γ * Q γ : ℝ) : ℂ) := by
      dsimp [b]; unfold Q; push_cast; field_simp [hγc]; ring
    have hpowb : b ^ (1 - (γ : ℂ) * α) * b ^ (1 - (γ : ℂ) * (α - b)) *
        b ^ (1 - (γ : ℂ) * ((α + b + α₂ + α₃) / 2 - (α + b))) =
        b ^ (1 - (γ : ℂ) * ((α - b + α₂ + α₃ - 2 * Q γ) / 2)) *
        b ^ (1 - (γ : ℂ) * ((α - b + α₂ + α₃) / 2 - α₂)) *
        b ^ (1 - (γ : ℂ) * ((α - b + α₂ + α₃) / 2 - α₃)) / b ^ ((γ * Q γ : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ hb, ← Complex.cpow_add _ _ hb, ← Complex.cpow_add _ _ hb,
        ← Complex.cpow_add _ _ hb, hExp, Complex.cpow_sub _ _ hb]
    have hshA : shiftCoeffA γ (γ / 2) α α₂ α₃ =
        lFun (-q) * lFun (b * α) * lFun (b * (α - b)) * lFun (b * ((α + b + α₂ + α₃) / 2 - (α + b))) /
          (lFun (b * ((α - b + α₂ + α₃ - 2 * Q γ) / 2)) * lFun (b * ((α - b + α₂ + α₃) / 2 - α₃)) *
            lFun (b * ((α - b + α₂ + α₃) / 2 - α₂))) := by
      unfold shiftCoeffA; dsimp [q, b]; congr 3 <;> ring
    change Tc ^ _ * k α * k (α - b) * k _ = _ * Tc ^ _ * _ * _ * _
    rw [hpow, hshA]; dsimp [k]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    have hbq : b ^ ((γ * Q γ : ℝ) : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hb)
    have hbaseDiv : Tc * b ^ ((γ * Q γ : ℝ) : ℂ) * (-lFun (-q)) = (Real.pi : ℂ) * μ := by
      have hh := hbaseId
      field_simp [hpi, hμc] at hh
      linear_combination hh
    set A := Tc ^ ((2 * Q γ - (α - b + α₂ + α₃)) / γ)
    set L0 := lFun (b * ((α - b + α₂ + α₃ - 2 * Q γ) / 2))
    set L2 := lFun (b * ((α - b + α₂ + α₃) / 2 - α₂))
    set L3 := lFun (b * ((α - b + α₂ + α₃) / 2 - α₃))
    set L := lFun (b * α) * lFun (b * (α - b)) * lFun (b * ((α + b + α₂ + α₃) / 2 - (α + b)))
    set S := b ^ (1 - (γ : ℂ) * ((α - b + α₂ + α₃ - 2 * Q γ) / 2)) *
      b ^ (1 - (γ : ℂ) * ((α - b + α₂ + α₃) / 2 - α₂)) *
      b ^ (1 - (γ : ℂ) * ((α - b + α₂ + α₃) / 2 - α₃))
    have hR : -(1 / ((Real.pi : ℂ) * μ)) *
      (lFun (-q) * lFun (b * α) * lFun (b * (α - b)) * lFun (b * ((α + b + α₂ + α₃) / 2 - (α + b))) /
        (L0 * L3 * L2)) * A *
      (L0 * b ^ (1 - (γ : ℂ) * ((α - b + α₂ + α₃ - 2 * Q γ) / 2))) *
      (L2 * b ^ (1 - (γ : ℂ) * ((α - b + α₂ + α₃) / 2 - α₂))) *
      (L3 * b ^ (1 - (γ : ℂ) * ((α - b + α₂ + α₃) / 2 - α₃))) =
      -(1 / ((Real.pi : ℂ) * μ)) * lFun (-q) * A * L * S := by
      rw [show lFun (-q) * lFun (b * α) * lFun (b * (α - b)) * lFun (b * ((α + b + α₂ + α₃) / 2 - (α + b))) =
        lFun (-q) * L by dsimp [L]; ring]
      dsimp [S]; field_simp [hL0, hL2, hL3]
    change (A / Tc) * _ * _ * _ = _
    rw [show (A / Tc) * (lFun (b * α) * b ^ (1 - (γ : ℂ) * α)) *
      (lFun (b * (α - b)) * b ^ (1 - (γ : ℂ) * (α - b))) *
      (lFun (b * ((α + b + α₂ + α₃) / 2 - (α + b))) * b ^ (1 - (γ : ℂ) * ((α + b + α₂ + α₃) / 2 - (α + b)))) =
      (A / Tc) * L * (S / b ^ ((γ * Q γ : ℝ) : ℂ)) by rw [← hpowb]; dsimp [L]; ring, hR]
    field_simp [hTc, hpi, hμc, hbq]
    linear_combination -A * L * S * hbaseDiv

end DOZZ.Proofs
