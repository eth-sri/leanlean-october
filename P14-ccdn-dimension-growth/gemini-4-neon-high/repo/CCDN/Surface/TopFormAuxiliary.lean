/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.AffineHypersurfaceAuxiliary
import CCDN.ForMathlib.MvPolynomial
import CCDN.Height.ScaledHypersurfaceHeight
import CCDN.Surface.TopFormAuxiliaryEstimate
import CCDN.Surface.TopFormBadPrimes

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def topFormAuxiliaryConstant (n : ℕ) : ℝ :=
  affineHypersurfaceAuxiliaryConstant n *
    ((n + 1 : ℝ) * Real.exp (2 * mertensError + 1) * hypersurfaceHeightConstant (n + 2) + 2)

lemma topFormAuxiliaryConstant_pos (n : ℕ) : 0 < topFormAuxiliaryConstant n := by
  have := affineHypersurfaceAuxiliaryConstant_pos n
  have := zero_le_one.trans (hypersurfaceHeightConstant_one_le (n + 2))
  unfold topFormAuxiliaryConstant; positivity

theorem top_form_auxiliary_rational {n : ℕ}
    (f : MvPolynomial (Fin (n + 2)) ℤ) (hir : HasAbsIrreducibleTopForm f) {B : ℝ} (hB : 1 ≤ B) :
    ∃ g : MvPolynomial (Fin (n + 2)) ℤ, g ≠ 0 ∧
      ¬ map (Int.castRingHom ℚ) f ∣ map (Int.castRingHom ℚ) g ∧
      (g.totalDegree : ℝ) ≤ topFormAuxiliaryConstant n *
        (f.totalDegree : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) *
          B ^ (1 / (f.totalDegree : ℝ) ^ (1 / (n + 1 : ℝ))) ∧
      ∀ x : IntPoint (n + 2), InBox x B → eval x f = 0 → eval x g = 0 := by
  obtain ⟨c, u, hc, huprim, he⟩ := exists_primitive_integer_factor f fun hz => hir.ne_zero (by simp [hz])
  obtain ⟨huDeg, huTop⟩ := absolute_top_irreducible_of_integer_scalar_factor hc he hir
  have huIr := huprim.irreducible_of_absolute_top huTop
  have hd := absolute_integer_polynomial_totalDegree_pos u (absolute_irreducible_of_top_homogeneousComponent_irreducible u huTop)
  let F := homogeneousComponent u.totalDegree u
  have hF0 : F ≠ 0 := homogeneousComponent_totalDegree_ne_zero huIr.ne_zero
  have hFd : F.totalDegree = u.totalDegree := (homogeneousComponent_isHomogeneous _ _).totalDegree hF0
  have hbf := hypersurface_badPrime_fractional_height_bound F hF0 hFd (r := n + 1) (by omega) hd
  have hratio : hypersurfaceBadPrimeFactor u /
      (integerCoefficientHeight F : ℝ) ^ (1 / ((n + 1 : ℝ) * u.totalDegree * (u.totalDegree : ℝ) ^ (1 / (n + 1 : ℝ)))) ≤
      (n + 1 : ℝ) * Real.exp (2 * mertensError + 1) * hypersurfaceHeightConstant (n + 2) :=
    (div_le_div_of_nonneg_right (hypersurfaceBadPrimeFactor_le_top_homogeneousComponent u huTop) (by positivity)).trans
      (by simpa only [Nat.cast_add, Nat.cast_one] using hbf)
  obtain ⟨g, ⟨hg0, hgnd, hgz⟩, hgdeg⟩ := affine_hypersurface_auxiliary u huprim huIr hd hB
  refine ⟨g, hg0, fun h => hgnd (huprim.rational_map_dvd_iff.mp ((map_dvd (map (Int.castRingHom ℚ)) ⟨C c, by rw [he]; ring⟩).trans h)), ?_,
    fun x hx hxf => by rw [he, eval_mul, eval_C] at hxf; exact hgz x hx ((mul_eq_zero.mp hxf).resolve_left hc)⟩
  rw [← huDeg]
  refine hgdeg.trans ?_
  have hh := mul_le_mul_of_nonneg_left
    (affineAuxiliaryDegreeExpression_le_of_badPrime_ratio n hd hB (leading_height_one_le u huIr.ne_zero) hratio)
    (affineHypersurfaceAuxiliaryConstant_pos n).le
  unfold topFormAuxiliaryConstant; convert hh using 1; ring

end
end CCDN
