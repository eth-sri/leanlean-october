/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IdealZeroLocus
public import CCDN.Height.Box
public import CCDN.Hilbert.AffineCurveDegree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CCDN.Hilbert.CompleteIntersectionGridBound
import CCDN.Hypersurface.NonabsoluteSurfaceCount

/-! Dimension growth for non-geometrically-irreducible rational hypersurfaces. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem proper_intersection_count_le_box {n d : ℕ}
    (f g : CoordinatePolynomial (n + 2)) (hf : Prime f) (hfg : ¬ f ∣ g)
    (hfd : f.totalDegree ≤ d) (hgd : g.totalDegree ≤ d) {B : ℝ} (hB : 0 ≤ B) :
    (count (zeroLocus f ∩ zeroLocus g) B : ℝ) ≤
      (n + 2 : ℝ) ^ n * (d : ℝ) ^ 2 * (2 * B + 1) ^ n := by
  classical
  let T := integralPoints (zeroLocus f ∩ zeroLocus g) B
  let S := (Finset.Icc (-⌊B⌋) ⌊B⌋).image fun t : ℤ => (t : ℚ)
  have hgrid := proper_intersection_grid_card_le f g hf hfg hfd hgd S (fun x : T => rationalPoint x.1)
    (fun _ _ h => Subtype.ext (funext fun j => Int.cast_injective (congrFun h j)))
    (fun x j => Finset.mem_image.mpr ⟨x.1 j, by
      obtain ⟨hlo, hhi⟩ := abs_le.mp ((mem_integralPoints.mp x.2).1 j)
      have hn : -(x.1 j) ≤ ⌊B⌋ := Int.le_floor.mpr (by push_cast; linarith)
      exact Finset.mem_Icc.mpr ⟨by omega, Int.le_floor.mpr hhi⟩, rfl⟩)
    (fun x => (mem_integralPoints.mp x.2).2.1) (fun x => (mem_integralPoints.mp x.2).2.2)
  have hcard : (count (zeroLocus f ∩ zeroLocus g) B : ℝ) ≤ (n + 2 : ℝ) ^ n * (d : ℝ) ^ 2 * (S.card : ℝ) ^ n := by
    exact_mod_cast (show T.card ≤ (n + 2) ^ n * d ^ 2 * S.card ^ n by simpa only [Fintype.card_coe] using hgrid)
  have hScard : (S.card : ℝ) ≤ 2 * B + 1 := by
    have hfloor : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
    dsimp only [S]
    rw [Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc,
      ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast; linarith [Int.floor_le B]
  exact hcard.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hScard n) (by positivity))

theorem nonabsolute_hypersurface_dimension_growth {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ}
    (f : CoordinatePolynomial (n + 2)) (hir : Irreducible f)
    (hred : ¬ Irreducible (map (algebraMap ℚ K) f)) {B : ℝ} (hB : 1 ≤ B) :
    (count (zeroLocus f) B : ℝ) ≤ (3 * (n + 2) : ℝ) ^ n * (f.totalDegree : ℝ) ^ 2 * B ^ n := by
  obtain ⟨g, _, hgd, hfg, hzero⟩ := nonabsolute_affine_auxiliary f hir hred
  have hh := (Nat.cast_le.mpr (count_mono (show zeroLocus f ⊆ zeroLocus f ∩ zeroLocus g from fun x hx => ⟨hx, hzero x hx⟩) le_rfl)).trans
    (proper_intersection_count_le_box f g hir.prime hfg le_rfl hgd (by linarith))
  exact (hh.trans (by gcongr; linarith : _ ≤ (n + 2 : ℝ) ^ n * (f.totalDegree : ℝ) ^ 2 * (3 * B) ^ n)).trans_eq
    (by simp only [mul_pow]; ring)

end
end CCDN
