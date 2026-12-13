/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Plane.FiniteFieldBadPlanes
import CCDN.Algebra.IntegerPolynomialAvoidance
import CCDN.Noether.ShearNormalization

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_integer_geometrically_good_plane_avoiding {σ : Type*} [Fintype σ]
    (f : MvPolynomial (Option σ) ℤ) (hir : AbsolutelyIrreducible f) (hd : 0 < f.totalDegree)
    (P : MvPolynomial (PlaneParameters (Option σ)) ℤ) (hP : P ≠ 0) :
    ∃ v : PlaneParameters (Option σ) → ℤ,
      (∀ i, 0 ≤ v i ∧ v i ≤ 2 * f.totalDegree ^ 3 + P.totalDegree) ∧ eval v P ≠ 0 ∧
      (bivariateMap (Int.castRingHom (AlgebraicClosure ℚ)) (universalPlaneSection f v)).natDegree = f.totalDegree ∧
      bivariateTotalDegree (bivariateMap (Int.castRingHom (AlgebraicClosure ℚ)) (universalPlaneSection f v)) = f.totalDegree ∧
      Irreducible (bivariateMap (Int.castRingHom (AlgebraicClosure ℚ)) (universalPlaneSection f v)) := by
  obtain ⟨rows, cols, hW, hdegree⟩ := exists_integer_universalPlane_badWitness f hir hd
  obtain ⟨v, hv, hvalue⟩ := exists_integer_grid_eval_ne_zero (universalPlaneBadWitness f rows cols * P)
    (mul_ne_zero hW hP) (2 * f.totalDegree ^ 3 + P.totalDegree)
    ((totalDegree_mul _ P).trans (Nat.add_le_add_right hdegree _))
  rw [eval_mul] at hvalue; obtain ⟨hvW, hvP⟩ := mul_ne_zero_iff.mp hvalue
  let φ := (Int.castRingHom (AlgebraicClosure ℚ)).comp (eval v)
  refine ⟨v, hv, hvP, by
    simpa only [φ, bivariateMap_comp_apply, universalPlaneSection] using
      universalPlaneBadWitness_good_specialization f hd (.of_charZero _) rows cols φ
        (by simpa only [φ, RingHom.comp_apply, Int.coe_castRingHom, ne_eq, Int.cast_eq_zero] using hvW)⟩

def bivariateEval {K : Type*} [CommRing K] (x y : K) : Polynomial (Polynomial K) →+* K :=
  (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (Polynomial.evalRingHom y))

lemma universalPlaneSection_eval {K σ : Type*} [CommRing K]
    (f : MvPolynomial σ K) (v : PlaneParameters σ → K) (x y : K) :
    bivariateEval x y (universalPlaneSection f v) = eval (fun i => v (i, 0) + v (i, 1) * x + v (i, 2) * y) f :=
  RingHom.congr_fun (show (bivariateEval x y).comp ((bivariateMap (eval v)).comp
      ((bivariatePolynomialEquiv _).toRingHom.comp (universalPlaneMap K σ).toRingHom)) =
      eval (fun i => v (i, 0) + v (i, 1) * x + v (i, 2) * y) from
    MvPolynomial.ringHom_ext
      (fun _ => by simp [bivariateEval, universalPlaneMap, bivariatePolynomialEquiv_C, bivariateMap])
      (fun _ => by simp [bivariateEval, universalPlaneMap, bivariatePolynomialEquiv_C,
        bivariatePolynomialEquiv_X_zero, bivariatePolynomialEquiv_X_one, bivariateMap])) f

def planeTriplePointsEquiv {K σ : Type*} [CommRing K] :
    (PlaneParameters σ → K) ≃ (Fin 3 → σ → K) where
  toFun v := ![fun i => v (i, 0), fun i => v (i, 0) + v (i, 1), fun i => v (i, 0) + v (i, 2)]
  invFun w i := ![w 0 i.1, w 1 i.1 - w 0 i.1, w 2 i.1 - w 0 i.1] i.2
  left_inv v := funext fun ⟨i, j⟩ => by fin_cases j <;> simp
  right_inv w := funext fun j => funext fun i => by fin_cases j <;> simp

lemma zero_universalPlaneSection_three_points {K σ : Type*} [CommRing K]
    (f : MvPolynomial σ K) (v : PlaneParameters σ → K)
    (hv : universalPlaneSection f v = 0) (j : Fin 3) : eval (planeTriplePointsEquiv v j) f = 0 := by
  have h0 := universalPlaneSection_eval f v 0 0; have h1 := universalPlaneSection_eval f v 1 0
  have h2 := universalPlaneSection_eval f v 0 1; rw [hv, map_zero] at h0 h1 h2
  fin_cases j
  · simpa [planeTriplePointsEquiv] using h0.symm
  · simpa [planeTriplePointsEquiv] using h1.symm
  · simpa [planeTriplePointsEquiv] using h2.symm

end
end CCDN
