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

/-! # The dual DOZZ formula shift on its finite generic locus -/

@[expose] public section

open Complex Filter Set Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

/-- The DOZZ formula shift by `2/γ`, proved directly on a codiscrete finite locus. -/
theorem dozzFormula_shift_binv {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hγk : ∀ k : ℕ, 4 / γ ^ 2 ≠ (k : ℝ)) {μ : ℝ} (hμ : 0 < μ)
    (hU : IsUpsilon γ U) (α₂ α₃ : ℂ) :
    ∀ᶠ α₁ in codiscrete ℂ,
      dozzFormula γ μ U (α₁ + 2 / γ) α₂ α₃ =
        -(1 / (Real.pi * dualMu γ μ)) * shiftCoeffA γ (2 / γ) α₁ α₂ α₃ *
          dozzFormula γ μ U (α₁ - 2 / γ) α₂ α₃ := by
  let c : ℂ := 2 / (γ : ℂ)
  let s : ℂ := ((γ / 2 : ℝ) : ℂ)
  let k : ℂ → ℂ := fun z => lFun (c * z) * s ^ (4 / (γ : ℂ) * z - 1)
  let Tc : ℂ := ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ)
  let rR : ℝ := 4 / γ ^ 2
  let r : ℂ := (rR : ℂ)
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hc : c ≠ 0 := div_ne_zero (by norm_num) hγc
  have hsR : 0 < γ / 2 := by positivity
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr hsR.ne'
  have hbase := dozzBase_pos hγ hγ2 hμ
  have hTpos : 0 < dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) := mul_pos hbase (Real.rpow_pos_of_pos hsR _)
  have hTc : Tc ≠ 0 := Complex.ofReal_ne_zero.mpr hTpos.ne'
  have hrpos : 0 < rR := by dsimp [rR]; positivity
  have hrne0 : r ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
  have hrComplex : r = 4 / (γ : ℂ) ^ 2 := by dsimp [r, rR]; push_cast; ring
  have hΓr : Complex.Gamma r ≠ 0 := by rw [show r = (rR : ℂ) from rfl, Complex.Gamma_ofReal]; exact_mod_cast (Real.Gamma_pos_of_pos hrpos).ne'
  have hΓnegr : Complex.Gamma (-r) ≠ 0 := Complex.Gamma_ne_zero fun n hn =>
    hγk n (by exact_mod_cast (show (rR : ℂ) = n from neg_inj.mp hn))
  have hΓ1r : Complex.Gamma (1 - r) ≠ 0 := Complex.Gamma_ne_zero fun n hn =>
    hγk (n + 1) (by
      have h1 : 1 - rR = -(n : ℝ) := by exact_mod_cast (show (1 - (rR : ℂ)) = -(n : ℂ) from hn)
      push_cast; linarith)
  have hLr : lFun r ≠ 0 := div_ne_zero hΓr hΓ1r
  have hbaseId : Tc ^ r * (-(lFun (-r)) / (Real.pi * dualMu γ μ)) = s ^ ((4 * Q γ / γ : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hDpowC : ((dozzBase γ μ : ℝ) : ℂ) ^ r ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hbase.ne'))
    have hLprod := lFun_mul_neg hrne0 hΓr hΓnegr
    have hcoef : ((dozzBase γ μ : ℝ) : ℂ) ^ r * (-(lFun (-r)) / (Real.pi * dualMu γ μ)) = 1 / r ^ 2 := by
      have hLp' : lFun r * lFun (-r) * r ^ 2 = -1 := by rw [hLprod]; field_simp [hrne0]
      change ((dozzBase γ μ : ℝ) : ℂ) ^ r * (-(lFun (-r)) / (Real.pi * (((dozzBase γ μ : ℝ) : ℂ) ^ r / (Real.pi * lFun r)))) = _
      field_simp [hpi, hLr, hDpowC, hrne0]
      linear_combination -hLp'
    have hTpow : Tc ^ r = (((dozzBase γ μ : ℝ) : ℂ) ^ r) * ((γ / 2 : ℝ) ^ (rR * (2 - γ ^ 2 / 2)) : ℝ) := by
      dsimp [Tc, r]
      rw [← Complex.ofReal_cpow hTpos.le, Real.mul_rpow hbase.le (Real.rpow_nonneg hsR.le _),
        ← Real.rpow_mul hsR.le, mul_comm (2 - γ ^ 2 / 2), Complex.ofReal_mul, Complex.ofReal_cpow hbase.le]
    have hsum : rR * (2 - γ ^ 2 / 2) + 4 = 4 * Q γ / γ := by dsimp [rR]; unfold Q; field_simp [hγ.ne']; ring
    have hsc : (γ / 2) ^ (rR * (2 - γ ^ 2 / 2)) * (1 / rR ^ 2) = (γ / 2) ^ (4 * Q γ / γ) := by
      have h4 : (1 : ℝ) / rR ^ 2 = (γ / 2) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; dsimp [rR]; field_simp [hγ.ne']; ring
      rw [h4, ← Real.rpow_add hsR, hsum]
    rw [hTpow, mul_comm (((dozzBase γ μ : ℝ) : ℂ) ^ r), mul_assoc, hcoef,
      show 1 / r ^ 2 = ((1 / rR ^ 2 : ℝ) : ℂ) by dsimp [r]; push_cast; ring, ← Complex.ofReal_mul, hsc,
      show s ^ ((4 * Q γ / γ : ℝ) : ℂ) = (((γ / 2) ^ (4 * Q γ / γ) : ℝ) : ℂ) by dsimp [s]; rw [Complex.ofReal_cpow hsR.le]]
  have hhalfc : c / 2 ≠ 0 := div_ne_zero hc (by norm_num)
  have hnhalfc : -c / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)
  have hcCast : c = ((2 / γ : ℝ) : ℂ) := by dsimp [c]; push_cast; ring
  refine dozzFormula_shift_of_step hγ hU (s := c) (k := k) α₂ α₃ ?_ ?_
  · filter_upwards
      [eventually_affine_ne_neg_nat (c := c) (d := 0) hc,
       eventually_affine_ne_neg_nat (c := c) (d := -c ^ 2) hc,
       eventually_affine_ne_neg_nat (c := c / 2) (d := c * ((α₂ + α₃ - c - 2 * Q γ) / 2)) hhalfc,
       eventually_affine_ne_neg_nat (c := -c / 2) (d := c * ((α₂ + α₃ - c) / 2)) hnhalfc,
       eventually_affine_ne_neg_nat (c := c / 2) (d := c * ((-α₂ + α₃ - c) / 2)) hhalfc,
       eventually_affine_ne_neg_nat (c := c / 2) (d := c * ((α₂ - α₃ - c) / 2)) hhalfc]
      with α hA hAm h0 h1 h2 h3
    have sh : ∀ z, (∀ n : ℕ, c * z ≠ -(n : ℂ)) → U (z + c) = k z * U z := fun z hz => by
      have h := IsUpsilon.shift_binv hγ hγ2 hU z (by simpa [c, div_mul_eq_mul_div] using hz)
      have hs' : ((γ / 2 : ℝ) : ℂ) = (γ : ℂ) / 2 := by push_cast; ring
      simpa [k, c, s, hs', div_mul_eq_mul_div] using h
    have hUα := sh α (by simpa using hA)
    have hUαm := sh (α - c) fun n hn => hAm n (by linear_combination hn)
    rw [show α - c + c = α by ring] at hUαm
    refine ⟨by rw [hUα, hUαm]; ring, ?_, ?_, ?_, ?_⟩
    · rw [show (α + c + α₂ + α₃ - 2 * Q γ) / 2 = (α - c + α₂ + α₃ - 2 * Q γ) / 2 + c by ring]
      exact sh _ fun n hn => h0 n (by linear_combination hn)
    · rw [show (α - c + α₂ + α₃) / 2 - (α - c) = (α + c + α₂ + α₃) / 2 - (α + c) + c by ring]
      exact sh _ fun n hn => h1 n (by linear_combination hn)
    · rw [show (α + c + α₂ + α₃) / 2 - α₂ = (α - c + α₂ + α₃) / 2 - α₂ + c by ring]
      exact sh _ fun n hn => h2 n (by linear_combination hn)
    · rw [show (α + c + α₂ + α₃) / 2 - α₃ = (α - c + α₂ + α₃) / 2 - α₃ + c by ring]
      exact sh _ fun n hn => h3 n (by linear_combination hn)
  · filter_upwards
      [eventually_affine_lFun_ne_zero (c := c / 2) (d := c * ((α₂ + α₃ - c - 2 * Q γ) / 2)) hhalfc,
       eventually_affine_lFun_ne_zero (c := c / 2) (d := c * ((-α₂ + α₃ - c) / 2)) hhalfc,
       eventually_affine_lFun_ne_zero (c := c / 2) (d := c * ((α₂ - α₃ - c) / 2)) hhalfc]
      with α hl0 hl2 hl3
    have hL0 : lFun (c * ((α - c + α₂ + α₃ - 2 * Q γ) / 2)) ≠ 0 := by convert hl0 using 2; ring
    have hL2 : lFun (c * ((α - c + α₂ + α₃) / 2 - α₂)) ≠ 0 := by convert hl2 using 2; ring
    have hL3 : lFun (c * ((α - c + α₂ + α₃) / 2 - α₃)) ≠ 0 := by convert hl3 using 2; ring
    have hpow : Tc ^ ((2 * Q γ - (α + c + α₂ + α₃)) / γ) = Tc ^ ((2 * Q γ - (α - c + α₂ + α₃)) / γ) / Tc ^ r := by
      rw [show (2 * Q γ - (α + c + α₂ + α₃)) / (γ : ℂ) = (2 * Q γ - (α - c + α₂ + α₃)) / (γ : ℂ) - r by
        dsimp [c]; rw [hrComplex]; field_simp [hγc]; ring, Complex.cpow_sub _ _ hTc]
    have hExp : (4 / (γ : ℂ) * α - 1) + (4 / (γ : ℂ) * (α - c) - 1) +
        (4 / (γ : ℂ) * ((α + c + α₂ + α₃) / 2 - (α + c)) - 1) =
        ((4 / (γ : ℂ) * ((α - c + α₂ + α₃ - 2 * Q γ) / 2) - 1) +
          (4 / (γ : ℂ) * ((α - c + α₂ + α₃) / 2 - α₂) - 1) +
          (4 / (γ : ℂ) * ((α - c + α₂ + α₃) / 2 - α₃) - 1)) + ((4 * Q γ / γ : ℝ) : ℂ) := by
      dsimp [c]; unfold Q; push_cast; field_simp [hγc]; ring
    have hpows : s ^ (4 / (γ : ℂ) * α - 1) * s ^ (4 / (γ : ℂ) * (α - c) - 1) *
        s ^ (4 / (γ : ℂ) * ((α + c + α₂ + α₃) / 2 - (α + c)) - 1) =
        s ^ (4 / (γ : ℂ) * ((α - c + α₂ + α₃ - 2 * Q γ) / 2) - 1) *
        s ^ (4 / (γ : ℂ) * ((α - c + α₂ + α₃) / 2 - α₂) - 1) *
        s ^ (4 / (γ : ℂ) * ((α - c + α₂ + α₃) / 2 - α₃) - 1) * s ^ ((4 * Q γ / γ : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ hs, ← Complex.cpow_add _ _ hs, ← Complex.cpow_add _ _ hs,
        ← Complex.cpow_add _ _ hs, hExp, Complex.cpow_add _ _ hs]
    have hshA : shiftCoeffA γ (2 / γ) α α₂ α₃ =
        lFun (-r) * lFun (c * α) * lFun (c * (α - c)) * lFun (c * ((α + c + α₂ + α₃) / 2 - (α + c))) /
          (lFun (c * ((α - c + α₂ + α₃ - 2 * Q γ) / 2)) * lFun (c * ((α - c + α₂ + α₃) / 2 - α₃)) *
            lFun (c * ((α - c + α₂ + α₃) / 2 - α₂))) := by
      unfold shiftCoeffA; rw [hrComplex]; dsimp [c]; congr 3 <;> ring
    change Tc ^ _ * k α * k (α - c) * k _ = _ * Tc ^ _ * _ * _ * _
    rw [hpow, hshA]; dsimp [k]
    have hTrne : Tc ^ r ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hTc)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdm : dualMu γ μ ≠ 0 := div_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hbase.ne')))
      (mul_ne_zero hpi hLr)
    set A := Tc ^ ((2 * Q γ - (α - c + α₂ + α₃)) / γ)
    set L0 := lFun (c * ((α - c + α₂ + α₃ - 2 * Q γ) / 2))
    set L2 := lFun (c * ((α - c + α₂ + α₃) / 2 - α₂))
    set L3 := lFun (c * ((α - c + α₂ + α₃) / 2 - α₃))
    set L := lFun (c * α) * lFun (c * (α - c)) * lFun (c * ((α + c + α₂ + α₃) / 2 - (α + c)))
    set S := s ^ (4 / (γ : ℂ) * ((α - c + α₂ + α₃ - 2 * Q γ) / 2) - 1) *
      s ^ (4 / (γ : ℂ) * ((α - c + α₂ + α₃) / 2 - α₂) - 1) *
      s ^ (4 / (γ : ℂ) * ((α - c + α₂ + α₃) / 2 - α₃) - 1)
    have hR : -(1 / ((Real.pi : ℂ) * dualMu γ μ)) *
      (lFun (-r) * lFun (c * α) * lFun (c * (α - c)) * lFun (c * ((α + c + α₂ + α₃) / 2 - (α + c))) /
        (L0 * L3 * L2)) * A *
      (L0 * s ^ (4 / (γ : ℂ) * ((α - c + α₂ + α₃ - 2 * Q γ) / 2) - 1)) *
      (L2 * s ^ (4 / (γ : ℂ) * ((α - c + α₂ + α₃) / 2 - α₂) - 1)) *
      (L3 * s ^ (4 / (γ : ℂ) * ((α - c + α₂ + α₃) / 2 - α₃) - 1)) =
      -(1 / ((Real.pi : ℂ) * dualMu γ μ)) * lFun (-r) * A * L * S := by
      rw [show lFun (-r) * lFun (c * α) * lFun (c * (α - c)) * lFun (c * ((α + c + α₂ + α₃) / 2 - (α + c))) =
        lFun (-r) * L by dsimp [L]; ring]
      dsimp [S]; field_simp [hL0, hL2, hL3]
    rw [hR]
    calc _ = (A / Tc ^ r) * L * (S * (Tc ^ r * (-(lFun (-r)) / (Real.pi * dualMu γ μ)))) := by
          rw [hbaseId, ← hpows]; dsimp [L]; ring
      _ = _ := by field_simp [hTrne, hpi, hdm]

end DOZZ.Proofs
