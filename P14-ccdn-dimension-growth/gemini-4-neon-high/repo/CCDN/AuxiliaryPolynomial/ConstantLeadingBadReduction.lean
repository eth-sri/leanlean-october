/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.BivariateTotalDegree
public import CCDN.Noether.ClosedFormHeight
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import CCDN.Determinant.ClosedFormIntegerMinor
import CCDN.Determinant.ClosedFormMinorCharge
import CCDN.ForMathlib.Matrix
import CCDN.Noether.ClosedFormScaling

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Real

lemma bivariate_leadingCoeff_eq_constant {R : Type*} [CommRing R]
    (f : R[X][X]) (htotal : bivariateTotalDegree f ≤ f.natDegree) :
    f.leadingCoeff = C (f.leadingCoeff.coeff 0) := by
  by_cases hc : f.leadingCoeff = 0
  · simp [hc]
  have h := bivariateTotalDegree_coeff_le f f.natDegree f.leadingCoeff.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hc)
  exact eq_C_of_natDegree_eq_zero (by omega)

def BivariateBadReduction (f : ℤ[X][X]) (d p : ℕ) : Prop :=
  ∃ hp : p.Prime, let _ : Fact p.Prime := ⟨hp⟩
    let fₚ := bivariateMap (Int.castRingHom (AlgebraicClosure (ZMod p))) f
    bivariateTotalDegree fₚ ≠ d ∨ ¬Irreducible fₚ

theorem exists_full_outer_bad_prime_witness
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (d : ℕ) (hd : 1 ≤ d) (f : ℤ[X][X]) (hdeg : f.natDegree = d)
    (htotal : bivariateTotalDegree f ≤ d)
    (hir : Irreducible (bivariateMap (Int.castRingHom F) f))
    (H : ℝ) (hH : 1 ≤ H) (hcoeff : BivariateCoefficientBound f H) :
    ∃ D : ℤ, 0 < D ∧
      Real.log D ≤ (27 * (d : ℝ) ^ 4) * (1 + 2 * Real.log H / (d : ℝ) ^ 2) ∧
      ∀ p : ℕ, d < p → BivariateBadReduction f d p → (p : ℤ) ∣ D := by
  have hf : f ≠ 0 := fun hz => hir.ne_zero (by rw [hz, map_zero])
  let a := f.leadingCoeff.coeff 0
  have hl : f.leadingCoeff = C a := bivariate_leadingCoeff_eq_constant f (hdeg ▸ htotal)
  have ha : a ≠ 0 := fun hz => (Polynomial.leadingCoeff_ne_zero.mpr hf) (by rw [hl, hz, map_zero])
  have haF : (a : F) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hnF : (Polynomial.mapRingHom (Int.castRingHom F)) f.leadingCoeff ≠ 0 := by
    rw [hl]; exact show Polynomial.map (Int.castRingHom F) (C a) ≠ 0 by
      rw [Polynomial.map_C]; exact Polynomial.C_ne_zero.mpr haF
  have hr := closedForm_rank_lower_of_constant_leading d (a : F) haF
    (bivariateMap (Int.castRingHom F) f)
    ((leadingCoeff_map_of_leadingCoeff_ne_zero _ hnF).trans
      (by rw [hl]; change Polynomial.map (Int.castRingHom F) (C a) = _; rw [Polynomial.map_C]; rfl))
    hir ((natDegree_map_of_leadingCoeff_ne_zero _ hnF).trans hdeg)
  obtain ⟨r, c, _, _, hdet⟩ := Matrix.exists_det_submatrix_ne_zero_of_le_rank
    (closedFormCoefficientMatrix d (bivariateMap (Int.castRingHom F) f)) (2 * d ^ 2 - 1) (by omega)
  let D := ((closedFormCoefficientMatrix d f).submatrix r c).det
  have hD : D ≠ 0 := fun hz => hdet (by rw [← closedForm_minor_map, show ((closedFormCoefficientMatrix d f).submatrix r c).det = 0 from hz, map_zero])
  refine ⟨|a * D|, abs_pos.mpr (mul_ne_zero ha hD), ?_, fun p hp hbad => (dvd_abs _ _).mpr ?_⟩
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have ha0 : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hD0 : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD
    have hla := Real.log_le_log (abs_pos.mpr ha0) (hcoeff f.natDegree 0)
    have hminor := closedForm_minor_log_height d (2 * d ^ 2 - 1) hd (by omega) f H hH hcoeff
      hdeg.le (fun i => (bivariate_coefficient_natDegree_le_totalDegree f i).trans htotal) r c hD
    rw [Int.cast_abs, Int.cast_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr ha0) (abs_ne_zero.mpr hD0),
      show (27 * (d : ℝ) ^ 4) * (1 + 2 * Real.log H / (d : ℝ) ^ 2) =
        (27 * (d : ℝ) ^ 4) * (1 + Real.log H / (d : ℝ) ^ 2) + 27 * (d : ℝ) ^ 2 * Real.log H by field_simp; ring]
    nlinarith [mul_nonneg (show 0 ≤ 27 * (d : ℝ) ^ 2 - 1 by nlinarith) (Real.log_nonneg hH)]
  · by_cases hpa : (p : ℤ) ∣ a
    · exact dvd_mul_of_dvd_left hpa _
    obtain ⟨hpp, hbad⟩ := hbad
    let : Fact p.Prime := ⟨hpp⟩
    let K := AlgebraicClosure (ZMod p)
    let g := bivariateMap (Int.castRingHom K) f
    have haK : (a : K) ≠ 0 := fun hz => hpa ((CharP.intCast_eq_zero_iff K p a).mp hz)
    have hnK : (Polynomial.mapRingHom (Int.castRingHom K)) f.leadingCoeff ≠ 0 := by
      rw [hl]; exact show Polynomial.map (Int.castRingHom K) (C a) ≠ 0 by
        rw [Polynomial.map_C]; exact Polynomial.C_ne_zero.mpr haK
    have ht : bivariateTotalDegree g ≤ d := (bivariateTotalDegree_map_le _ f).trans htotal
    have hdegK : g.natDegree = d := (natDegree_map_of_leadingCoeff_ne_zero _ hnK).trans hdeg
    have he : bivariateTotalDegree g = d := by have := bivariate_natDegree_le_totalDegree g; omega
    have hrK := closedForm_rank_drop_of_constant_leading d (by omega) (.of_charP hp) (a : K) haK g
      ((leadingCoeff_map_of_leadingCoeff_ne_zero _ hnK).trans
        (by rw [hl]; change Polynomial.map (Int.castRingHom K) (C a) = _; rw [Polynomial.map_C]; rfl))
      (hbad.resolve_left (not_ne_iff.mpr he)) hdegK ht
    exact dvd_mul_of_dvd_right (characteristic_dvd_closedForm_minor_of_rank_lt (K := K) p d (2 * d ^ 2 - 1) f r c (by dsimp only [g] at hrK; omega)) _

end
end CCDN
