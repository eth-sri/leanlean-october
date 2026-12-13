/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousTranslation
public import CCDN.Height.IntegerCoefficientHeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import CCDN.Algebra.HomogeneousChart
import CCDN.Height.MultivariateGridHeight
import CCDN.Height.PolynomialBoxHeight
import CCDN.Plane.HomogeneousLeadingCoefficient

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma log_nat_add_one_le_root {r d : ℕ} (hr : 0 < r) (hd : 0 < d) :
    Real.log ((d : ℝ) + 1) ≤ ((r : ℝ) + 1) * (d : ℝ) ^ (1 / (r : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hroot : (1 : ℝ) ≤ (d : ℝ) ^ (1 / (r : ℝ)) := Real.one_le_rpow hd1 (by positivity)
  have hlog := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ d) (by positivity : (0 : ℝ) < 1 / (r : ℝ))
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hh := Real.log_le_log (by positivity : (0 : ℝ) < d + 1) (show (d : ℝ) + 1 ≤ 2 * d by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at hh
  rw [div_div_eq_mul_div, div_one] at hlog
  nlinarith

theorem exists_hypersurface_coefficient_position {n r d : ℕ} (hr : 0 < r) (hd : 0 < d)
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    ∃ (a : Fin n → ℤ) (H : ℝ), (∀ j, 0 ≤ a j ∧ a j ≤ d) ∧ 1 ≤ H ∧
      CoefficientHeightLE f H ∧
      CoefficientHeightLE (homogeneousTranslation ℤ a f) H ∧
      Real.log H ≤
        Real.log |((MonomialOrder.lex.leadingCoeff (homogeneousTranslation ℤ a f) : ℤ) : ℝ)| +
          ((5 * (n : ℝ) + 5) * ((r : ℝ) + 1)) * d * (d : ℝ) ^ (1 / (r : ℝ)) := by
  have hc0 : affineChart n f ≠ 0 := fun hz =>
    hf0 (affineChart_injective_on_homogeneous hf (isHomogeneous_zero _ _ d) (by simpa only [map_zero] using hz))
  obtain ⟨a, ha, hval, hgrid⟩ := exists_integer_multivariate_grid_height_witness (affineChart n f)
    hc0 ((affineChart_totalDegree_le f).trans hf.totalDegree_le)
  have he : (homogeneousTranslation ℤ a f).coeff (Finsupp.single 0 d) = eval a (affineChart n f) := by
    rw [homogeneousTranslation_pure_first a f hf, affineChart_eval]
  have hlc := lex_leadingCoeff_eq_pure_first (homogeneousTranslation ℤ a f)
    (homogeneousTranslation_homogeneous a hf).totalDegree_le (he ▸ hval)
  let L := |((MonomialOrder.lex.leadingCoeff (homogeneousTranslation ℤ a f) : ℤ) : ℝ)|
  have hL : 1 ≤ L := by dsimp [L]; rw [hlc, he]; exact_mod_cast Int.one_le_abs hval
  have hcf : CoefficientHeightLE f (((d : ℝ) + 1) ^ (n * (d + 1)) * L) := fun m => by
    by_cases hm : m.degree = d
    · obtain ⟨j, rfl⟩ := homogeneousMonomials_surjective n d m hm
      simpa [L, hlc, he, ← affineChart_homogeneous_coefficient f hf j] using hgrid _
    · rw [hf.coeff_eq_zero hm, Int.cast_zero, abs_zero]; positivity
  let P := ((d : ℝ) + 1) ^ ((n + 1) * (d + 1) + (n + 1) + n * (d + 1) + 2 * d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP1 : 1 ≤ P := one_le_pow₀ (by linarith)
  refine ⟨a, P * L, ha, one_le_mul_of_one_le_of_one_le hP1 hL, fun m =>
    (hcf m).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) (by linarith)),
    fun m => ?_, ?_⟩
  · let V := ((d : ℝ) + 1) ^ (n + 1) * (((d : ℝ) + 1) ^ (n * (d + 1)) * L) * (((d : ℝ) + 1) ^ 2) ^ d
    have hh := integer_multivariate_coefficient_bound_of_grid (homogeneousTranslation ℤ a f)
      (homogeneousTranslation_homogeneous a hf).totalDegree_le (show 0 ≤ V by dsimp [V]; positivity) (fun z hz => by
        let w : Fin (n + 1) → ℤ := Fin.cons (z 0 : ℤ) fun j => (z j.succ : ℤ) + a j * (z 0 : ℤ)
        have hbox : InBox w (((d : ℝ) + 1) ^ 2) := fun j => Fin.cases (by
          have : (z 0 : ℝ) ≤ d := by exact_mod_cast hz 0
          simp only [w, Fin.cons_zero, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (z 0))]; nlinarith)
          (fun k => by
            have hz1 : (z k.succ : ℝ) ≤ d := by exact_mod_cast hz k.succ
            have hz0 : (z 0 : ℝ) ≤ d := by exact_mod_cast hz 0
            have ha0 : (0 : ℝ) ≤ a k := by exact_mod_cast (ha k).1
            have had : (a k : ℝ) ≤ d := by exact_mod_cast (ha k).2
            simp only [w, Fin.cons_succ, Int.cast_add, Int.cast_mul, Int.cast_natCast]
            rw [abs_of_nonneg (by positivity)]
            nlinarith [mul_le_mul had hz0 (Nat.cast_nonneg (z 0)) (Nat.cast_nonneg d)]) j
        have hb := polynomial_eval₂_box_bound f (((d : ℝ) + 1) ^ (n * (d + 1)) * L) (((d : ℝ) + 1) ^ 2)
          (by positivity) (one_le_pow₀ (by linarith)) hcf (fun j => (w j : ℝ)) hbox
        rw [hf.totalDegree hf0] at hb
        rw [homogeneousTranslation_eval]
        have hev : eval₂ (Int.castRingHom ℝ) (fun j => (w j : ℝ)) f = (eval w f : ℝ) :=
          (eval₂_comp (Int.castRingHom ℝ) w f).symm
        simpa only [hev, Fintype.card_fin, V] using hb) m
    convert hh using 1; dsimp only [P, V]; simp only [pow_add, pow_mul]; ring
  · rw [Real.log_mul (by linarith) (by linarith), show Real.log P = _ from Real.log_pow _ _]
    have h1 : (((n + 1) * (d + 1) + (n + 1) + n * (d + 1) + 2 * d : ℕ) : ℝ) ≤ (5 * (n : ℝ) + 5) * d := by
      push_cast; nlinarith
    have hmul := mul_le_mul h1 (log_nat_add_one_le_root hr hd) (Real.log_nonneg (by linarith)) (by positivity)
    dsimp only [L]; nlinarith

end
end CCDN
