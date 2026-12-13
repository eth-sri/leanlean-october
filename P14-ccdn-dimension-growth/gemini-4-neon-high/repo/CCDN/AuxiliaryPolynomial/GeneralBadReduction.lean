/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Analysis.PrimeCutoff
public import CCDN.AuxiliaryPolynomial.ConstantLeadingBadReduction
public import CCDN.Plane.FiniteFieldConstants
import CCDN.AuxiliaryPolynomial.BadPrimeCharge
import CCDN.ForMathlib.Log
import CCDN.Plane.ShearHeight

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Real

theorem exists_plane_bad_prime_witness
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (d : ℕ) (hd : 1 ≤ d) (f : ℤ[X][X]) (hdeg : bivariateTotalDegree f = d)
    (hir : Irreducible (bivariateMap (Int.castRingHom F) f))
    (H : ℝ) (hH : 1 ≤ H) (hcoeff : BivariateCoefficientBound f H) :
    ∃ D : ℤ, 0 < D ∧
      Real.log D ≤ (189 * (d : ℝ) ^ 4) * (1 + Real.log H / (d : ℝ) ^ 2) ∧
      ∀ p : ℕ, d < p → BivariateBadReduction f d p → (p : ℤ) ∣ D := by
  have hf : f ≠ 0 := fun hz => hir.ne_zero (by rw [hz, map_zero])
  obtain ⟨a, ha, hn, ht⟩ := exists_bounded_full_outer_shear f hf
  rw [hdeg] at ha hn ht
  let H' := ((d : ℝ) + 1) ^ (d + 2) * H
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hH' : 1 ≤ H' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hH
  obtain ⟨D, hD, hheight, hdiv⟩ := exists_full_outer_bad_prime_witness (F := F) d hd (bivariateShear ℤ (a : ℤ) f)
    hn ht.le (by rw [bivariateShear_map, bivariateShear_irreducible_iff]; exact hir) H' hH'
    (bivariateShear_bounded_coefficient_bound a d ha f hdeg.le H (by linarith) hcoeff)
  refine ⟨D, hD, ?_, fun p hp hbad => hdiv p hp ((bivariateBadReduction_shear_iff (a : ℤ) f d p).mpr hbad)⟩
  have hcost : ((d : ℝ) + 2) * Real.log ((d : ℝ) + 1) ≤ 3 * (d : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (Real.log_add_one_le_self (Nat.cast_nonneg (α := ℝ) d))
      (show 0 ≤ (d : ℝ) + 2 by positivity)
    nlinarith
  have hs : 1 + 2 * Real.log H' / (d : ℝ) ^ 2 ≤ 7 * (1 + Real.log H / (d : ℝ) ^ 2) := by
    dsimp only [H']
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
    push_cast
    apply le_of_mul_le_mul_right _ (show 0 < (d : ℝ) ^ 2 by positivity)
    have := Real.log_nonneg hH
    field_simp; nlinarith
  have := mul_le_mul_of_nonneg_left hs (show 0 ≤ 27 * (d : ℝ) ^ 4 by positivity)
  nlinarith

theorem plane_geometric_bad_prime_charge
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (d : ℕ) (hd : 1 ≤ d) (f : ℤ[X][X]) (hdeg : bivariateTotalDegree f = d)
    (hir : Irreducible (bivariateMap (Int.castRingHom F) f))
    (H : ℝ) (hH : 1 ≤ H) (hcoeff : BivariateCoefficientBound f H)
    (P : Finset ℕ) (hbad : ∀ p ∈ P, BivariateBadReduction f d p)
    (hlo : ∀ p ∈ P, stepanovThreshold (d : ℝ) < (p : ℝ)) :
    (∑ p ∈ P, Real.log p / p) ≤
      Real.log (1 + Real.log H / (d : ℝ) ^ 2) + Real.log 7 + 2 * mertensError + 1 := by
  obtain ⟨D, hD, hheight, hdiv⟩ := exists_plane_bad_prime_witness d hd f hdeg hir H hH hcoeff
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx : 1 ≤ 1 + Real.log H / (d : ℝ) ^ 2 :=
    le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hH) (sq_nonneg _))
  have hcut : (d : ℝ) ≤ 27 * (d : ℝ) ^ 4 := by nlinarith [sq_nonneg ((d : ℝ) ^ 2 - 1)]
  have h := bad_prime_charge_of_height (D := D) (L := 27 * (d : ℝ) ^ 4)
    (H := 7 * (1 + Real.log H / (d : ℝ) ^ 2)) P hD (fun p hp => (hbad p hp).choose)
    (fun p hp => hdiv p (by exact_mod_cast hcut.trans_lt (hlo p hp)) (hbad p hp))
    (by linarith) (by linarith) hlo (by nlinarith [hheight])
  rw [Real.log_mul (by norm_num) (by linarith)] at h
  linarith

end
end CCDN
