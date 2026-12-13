/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousChart
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CCDN.AuxiliaryPolynomial.PlaneBadPrimes
import CCDN.ForMathlib.MvPolynomial
import CCDN.Plane.Bezout

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma rational_map_totalDegree {σ : Type*} (f : MvPolynomial σ ℤ) :
    (MvPolynomial.map (Int.castRingHom ℚ) f).totalDegree = f.totalDegree :=
  totalDegree_map_of_injective Int.cast_injective _

lemma rational_irreducible_of_charZero_map {F σ : Type*} [Field F] [CharZero F]
    (f : MvPolynomial σ ℤ) (hf : Irreducible (MvPolynomial.map (Int.castRingHom F) f)) :
    Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) :=
  mvPolynomial_irreducible_of_field_map (algebraMap ℚ F) _
    (by simpa only [map_map, show (algebraMap ℚ F).comp (Int.castRingHom ℚ) = Int.castRingHom F by ext; simp] using hf)

theorem plane_chart_points_card_le_auxiliary_degree {d M t : ℕ}
    (f g : MvPolynomial (Fin 3) ℤ) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0)
    (hg : g.IsHomogeneous M) (hprim : PrimitiveIntegerPolynomial f)
    (hdchart : (affineChart 2 f).totalDegree = d)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) (affineChart 2 f)))
    (hnd : ¬ f ∣ g) (z : Fin t → Fin 2 → ℤ) (hinj : Function.Injective z)
    (hzf : ∀ i, eval (z i) (affineChart 2 f) = 0)
    (hzg : ∀ i, eval (Fin.cons 1 (z i)) g = 0) : t ≤ d * M := by
  have h := plane_common_zeros_card_le _ _ hir (rational_affineChart_not_dvd hf hf0 hg hprim hdchart hnd)
    (fun i j => (z i j : ℚ))
    (fun i j he => hinj (funext fun k => Int.cast_injective (congrFun he k)))
    (fun i => by have h := congrArg (Int.castRingHom ℚ) (hzf i); rwa [map_eval, map_zero] at h)
    (fun i => by have h := congrArg (Int.castRingHom ℚ) (hzg i); rwa [← affineChart_eval, map_eval, map_zero] at h)
  rw [Fintype.card_fin, rational_map_totalDegree, rational_map_totalDegree, hdchart] at h
  exact h.trans (Nat.mul_le_mul_left d ((affineChart_totalDegree_le g).trans hg.totalDegree_le))

lemma integer_zero_count_le_of_family_bound {n : ℕ} (f : MvPolynomial (Fin n) ℤ)
    (B R : ℝ)
    (hbound : ∀ (t : ℕ) (z : Fin t → Fin n → ℤ), Function.Injective z →
      (∀ i, eval (z i) f = 0) → (∀ i, InBox (z i) B) → (t : ℝ) ≤ R) :
    (count (zeroLocus (MvPolynomial.map (Int.castRingHom ℚ) f)) B : ℝ) ≤ R := by
  classical
  let S := integralPoints (zeroLocus (MvPolynomial.map (Int.castRingHom ℚ) f)) B
  let e := (Fintype.equivFin S).symm
  simpa only [Fintype.card_coe, S, count] using hbound _ (fun i => (e i).val)
    (Subtype.val_injective.comp e.injective)
    (fun i => Int.cast_injective (α := ℚ) (by
      change (Int.castRingHom ℚ) (eval (e i).val f) = 0; rw [map_eval]; exact (mem_integralPoints.mp (e i).property).2))
    (fun i => (mem_integralPoints.mp (e i).property).1)

end
end CCDN
