/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hypersurface.IntegerHyperplaneSlices
public import CCDN.Statements
import CCDN.Hypersurface.GoodHyperplane
import CCDN.Hypersurface.HyperplaneSliceCoordinates
import CCDN.Hypersurface.IntegerGoodHyperplaneSlices

/-! Dimension induction with a cubic degree cost per hyperplane slice. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

private theorem AffineHypersurfaceGrowth.succ {n e : ℕ} (h : AffineHypersurfaceGrowth n e) :
    AffineHypersurfaceGrowth (n + 1) (e + 3) := by
  classical
  obtain ⟨C, hC, hbound⟩ := h
  rw [show n + 3 = 3 + n by omega] at hbound
  unfold AffineHypersurfaceGrowth
  rw [show n + 1 + 3 = 3 + n + 1 by omega]
  refine ⟨(2 * (3 + n + 1 : ℕ) + 1) * C, by positivity, fun f hir hd B hB => ?_⟩
  let indexEquiv : Fin (3 + n + 1) ≃ Option (Fin (3 + n)) := finSuccEquiv' 0
  let F := rename indexEquiv f
  have hFdeg : F.totalDegree = f.totalDegree := totalDegree_renameEquiv indexEquiv f
  obtain ⟨D, a, hD, hDb, hab, _, hgood⟩ := exists_geometrically_good_hyperplane
    (homogeneousComponent F.totalDegree F) F.totalDegree (by omega)
    (homogeneousComponent_isHomogeneous _ _) (integer_top_irreducible_rename indexEquiv f hir)
  obtain ⟨g, hg⟩ := exists_integer_hyperplane_slice_models F D a hD hgood
  rw [hFdeg] at hDb hab
  have hK : 0 ≤ C * (f.totalDegree : ℝ) ^ e * B ^ (n + 1) := by positivity
  have hDB : 1 ≤ (f.totalDegree : ℝ) ^ 3 * B :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast (show 1 ≤ f.totalDegree by omega))) hB
  have hcount := count_le_of_integer_hyperplane_slices
    (zeroLocus (map (Int.castRingHom ℚ) f)) (graphIntegerNormal D a) 0 hD
    (fun k => zeroLocus (map (Int.castRingHom ℚ) (g k))) (H := (f.totalDegree : ℝ) ^ 3)
    (by positivity) (by linarith) hK
    (fun i => by simpa only [Nat.cast_pow] using graphIntegerNormal_height D a hDb hab i)
    (fun k x hx => integer_slice_map_of_option_equations f D a g (fun k => (hg k).2.2) B k x hx)
    fun k => by
      have hdeg : (g k).totalDegree = f.totalDegree := (hg k).1.trans hFdeg
      simpa only [hdeg] using hbound (g k) (hg k).2.1 (by omega) B hB
  exact (hcount.trans (mul_le_mul_of_nonneg_right
    (show 2 * (3 + n + 1 : ℕ) * ((f.totalDegree : ℝ) ^ 3) * B + 1 ≤
      (2 * (3 + n + 1 : ℕ) + 1) * (f.totalDegree : ℝ) ^ 3 * B by nlinarith) hK)).trans_eq
    (by rw [pow_add, pow_succ]; ring)

theorem affineHypersurfaceGrowth_of_surface {e : ℕ} (h : AffineHypersurfaceGrowth 0 e) :
    ∀ n, AffineHypersurfaceGrowth n (e + 3 * n)
  | 0 => h
  | n + 1 => (affineHypersurfaceGrowth_of_surface h n).succ

end
end CCDN
