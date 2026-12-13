/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousSlice
import CCDN.Algebra.ScaledHomogenizationPrimitive
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.Plane.Bezout

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem scaled_auxiliary_rational_not_dvd {n M : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hf0 : f ≠ 0) (hprim : PrimitiveIntegerPolynomial f)
    {p : ℕ} (hp : p.Prime) (hp0 : ¬ (p : ℤ) ∣ f.coeff 0)
    (g : MvPolynomial (Fin (n + 1)) ℤ) (hg : g.IsHomogeneous M)
    (hnd : ¬ scaledHomogenize f.totalDegree (p : ℤ) f ∣ g) :
    ¬ MvPolynomial.map (Int.castRingHom ℚ) f ∣
      MvPolynomial.map (Int.castRingHom ℚ) (homogeneousSlice n (p : ℤ) g) := fun hdiv => by
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine rational_homogeneousSlice_not_dvd hpZ (scaledHomogenize_homogeneous _ _ le_rfl)
    (scaledHomogenize_ne_zero _ hpZ hf0) hg (hprim.scaledHomogenize _ hp hp0)
    (by rw [homogeneousSlice_scaledHomogenize _ _ le_rfl,
      totalDegree_mul_of_isDomain (C_eq_zero.not.mpr (pow_ne_zero _ hpZ)) hf0, totalDegree_C, zero_add])
    hnd ?_
  rw [homogeneousSlice_scaledHomogenize _ _ le_rfl, map_mul, map_C]
  simp only [Int.coe_castRingHom, Int.cast_pow]
  exact ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ hpQ)).map C).mul_left_dvd.mpr hdiv

theorem scaled_plane_points_card_le_auxiliary_degree {M t : ℕ}
    (f : MvPolynomial (Fin 2) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f))
    {p : ℕ} (hp : p.Prime) (hp0 : ¬ (p : ℤ) ∣ f.coeff 0)
    (g : MvPolynomial (Fin 3) ℤ) (hg : g.IsHomogeneous M)
    (hnd : ¬ scaledHomogenize f.totalDegree (p : ℤ) f ∣ g)
    (z : Fin t → Fin 2 → ℤ) (hinj : Function.Injective z)
    (hz : ∀ i, eval (z i) f = 0)
    (hzg : ∀ i, eval (Fin.cons (p : ℤ) (z i)) g = 0) : t ≤ f.totalDegree * M := by
  have h := plane_common_zeros_card_le _ _ hir
    (scaled_auxiliary_rational_not_dvd f (fun h => hir.ne_zero (by simp [h])) hprim hp hp0 g hg hnd)
    (fun i j => (z i j : ℚ))
    (fun i j he => hinj (funext fun k => Int.cast_injective (congrFun he k)))
    (fun i => by have h := congrArg (Int.castRingHom ℚ) (hz i); rwa [map_eval, map_zero] at h)
    (fun i => by have h := congrArg (Int.castRingHom ℚ) (hzg i); rwa [← homogeneousSlice_eval, map_eval, map_zero] at h)
  rw [Fintype.card_fin, rational_map_totalDegree, rational_map_totalDegree] at h
  exact h.trans (Nat.mul_le_mul_left _ (homogeneousSlice_degree_le _ hg))

end
end CCDN
