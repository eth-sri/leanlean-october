/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Height.Box
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CCDN.Surface.AffineSurfaceCountLargeDegree
import CCDN.Surface.PrimitiveSurfaceFixedDegree
import CCDN.Surface.TopFormBadPrimes

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem affine_surface_dimension_growth :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : MvPolynomial (Fin 3) ℤ,
      HasAbsIrreducibleTopForm f →
      5 ≤ f.totalDegree → ∀ B : ℝ, 1 ≤ B →
      (count (zeroLocus (map (Int.castRingHom ℚ) f)) B : ℝ) ≤
        C * (f.totalDegree : ℝ) ^ 18 * B := by
  have hbd : ∀ t : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ f : MvPolynomial (Fin 3) ℤ, HasAbsIrreducibleTopForm f →
      5 ≤ f.totalDegree → f.totalDegree < t → ∀ B : ℝ, 1 ≤ B →
      (count (zeroLocus (map (Int.castRingHom ℚ) f)) B : ℝ) ≤ C * B := by
    intro t
    induction t with
    | zero => exact ⟨1, one_pos, fun _ _ _ ht => (Nat.not_lt_zero _ ht).elim⟩
    | succ t ih =>
      obtain ⟨C, hC, hbound⟩ := ih
      by_cases ht : 5 ≤ t
      · obtain ⟨C', hC', hbound'⟩ := primitive_surface_fixed_degree_linear_bound t ht
        refine ⟨C + C', by positivity, fun f hir hd hlt B hB => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
        · exact (hbound f hir hd hlt B hB).trans (by gcongr; linarith)
        · obtain ⟨c, u, hc, hprim, he⟩ := exists_primitive_integer_factor f fun hz => hir.ne_zero (by simp [hz])
          obtain ⟨hudeg, hutop⟩ := absolute_top_irreducible_of_integer_scalar_factor hc he hir
          have hzero : zeroLocus (map (Int.castRingHom ℚ) f) = zeroLocus (map (Int.castRingHom ℚ) u) := by
            ext x; change eval x _ = 0 ↔ eval x _ = 0
            rw [he, map_mul, map_C, eval_mul, eval_C]
            exact mul_eq_zero_iff_left (show (c : ℚ) ≠ 0 by exact_mod_cast hc)
          exact (hzero ▸ hbound' u hprim hutop (hudeg.trans heq) B hB).trans (by gcongr; linarith)
      · exact ⟨C, hC, fun f hir hd hlt => hbound f hir hd (by omega)⟩
  obtain ⟨Cbig, hCbig, hbig⟩ := affine_surface_count_large_degree
  obtain ⟨Csmall, hCsmall, hsmall⟩ := hbd topFormSurfaceThreshold
  refine ⟨Cbig + Csmall, by positivity, fun f hir hd B hB => ?_⟩
  have hdpow : 1 ≤ (f.totalDegree : ℝ) ^ 18 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ f.totalDegree by omega))
  by_cases hlarge : topFormSurfaceThreshold ≤ f.totalDegree
  · exact (hbig f hir hlarge B hB).trans (by gcongr; linarith)
  · calc _ ≤ Csmall * B := hsmall f hir hd (by omega) B hB
      _ ≤ (Cbig + Csmall) * 1 * B := by gcongr; linarith
      _ ≤ _ := by gcongr

end
end CCDN
