/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Height.Box
public import CCDN.Height.PrimitiveIntegerPolynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.Surface.CoefficientReduction
import CCDN.Surface.ResidueCover
import CCDN.Surface.RetainedCurveCount
import CCDN.Surface.TopFormBadPrimes
import Mathlib.Algebra.Order.Star.Real

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Finset

theorem primitive_surface_fixed_degree_linear_bound (d : ℕ) (hd : 5 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : MvPolynomial (Fin 3) ℤ, PrimitiveIntegerPolynomial f →
      HasAbsIrreducibleTopForm f →
      f.totalDegree = d → ∀ B : ℝ, 1 ≤ B →
      (count (zeroLocus (map (Int.castRingHom ℚ) f)) B : ℝ) ≤ C * B := by
  let K := surfaceCoefficientLogConstant d
  have hK := (surfaceCoefficientLogConstant_pos d).le
  obtain ⟨A₀, D, Cres, hA₀, hD, hCres, hres⟩ := exists_surface_small_curve_linear_cover d hd K hK
  obtain ⟨Ccurve, hCcurve, hcurve⟩ := retained_surface_curve_union_bound
  let Cret := Ccurve * ((d : ℝ) ^ 6 + A₀ * (D ^ 2 * (D + 1) + 1))
  have hCret : 0 ≤ Cret := by dsimp only [Cret]; positivity
  refine ⟨12 * (d : ℝ) ^ 2 + Cret + Cres + 1, by positivity, fun f hprim htop hfd B hB => ?_⟩
  subst d
  have habs := absolute_irreducible_of_top_homogeneousComponent_irreducible f htop
  have hir := rational_irreducible_of_charZero_map f habs
  have hf0 : f ≠ 0 := fun hz => hir.ne_zero (by rw [hz, map_zero])
  rcases primitive_surface_coefficient_reduction f hprim hir hB with hheight | hlarge
  · have hH : 1 ≤ (integerCoefficientHeight f : ℝ) := by exact_mod_cast integerCoefficientHeight_pos f hf0
    obtain ⟨small, δ, hS, hdeg, hbudget, hcover⟩ := hres f habs rfl hB hH
      (coefficient_abs_le_integerCoefficientHeight f) hheight
    have hret : (count (⋃ I ∈ small, idealZeroLocus I) B : ℝ) ≤ Cret * B :=
      hcurve f htop hd small δ A₀ D B hA₀ hD hB hS hdeg hbudget
    have hsing : (count (singularHypersurfaceLocus (map (Int.castRingHom ℚ) f)) B : ℝ) ≤ 9 * (f.totalDegree : ℝ) ^ 2 * B := by
      simpa only [rational_map_totalDegree, Nat.cast_one, Nat.cast_ofNat, pow_one,
        show (3 * (1 + 2) : ℝ) = 9 by norm_num] using singular_hypersurface_dimension_growth (n := 1) (map (Int.castRingHom ℚ) f) hir hB
    nlinarith [sq_nonneg (f.totalDegree : ℝ)]
  · nlinarith [sq_nonneg (f.totalDegree : ℝ)]

end
end CCDN
