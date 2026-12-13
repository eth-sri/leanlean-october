/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Plane.FiniteFieldConstants
public import CCDN.Plane.ParameterIncidence
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
import CCDN.AuxiliaryPolynomial.PlaneBadPrimes
import CCDN.Noether.ShearNormalization
import CCDN.Plane.CurveCount
import CCDN.Plane.FiniteFieldZeroPlanes

/-! Section-point bounds in the good, nonzero and unrestricted cases. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma bivariateEval_equiv {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) (t : Fin 2 → K) :
    bivariateEval (t 0) (t 1) (bivariatePolynomialEquiv K f) = eval t f :=
  RingHom.congr_fun (show (bivariateEval (t 0) (t 1)).comp (bivariatePolynomialEquiv K).toRingHom = eval t from
    MvPolynomial.ringHom_ext (fun _ => by simp [bivariateEval, bivariatePolynomialEquiv_C])
      (fun i => by fin_cases i <;> simp [bivariateEval, bivariatePolynomialEquiv_X_zero, bivariatePolynomialEquiv_X_one])) f

def planeSectionPolynomial {K σ : Type*} [CommRing K]
    (f : MvPolynomial σ K) (v : PlaneParameters σ → K) : MvPolynomial (Fin 2) K :=
  (bivariatePolynomialEquiv K).symm (universalPlaneSection f v)

lemma planeSectionPolynomial_totalDegree {K σ : Type*} [CommRing K]
    (f : MvPolynomial σ K) (v : PlaneParameters σ → K) :
    (planeSectionPolynomial f v).totalDegree ≤ f.totalDegree :=
  universalPlanePolynomial_specialization_totalDegree f (eval v)

private lemma planeSectionPoints_card_eq {K σ : Type*} [CommRing K]
    (f : MvPolynomial σ K) (v : PlaneParameters σ → K) :
    Nat.card (PlaneSectionPoints f v) = Nat.card {t : Fin 2 → K // eval t (planeSectionPolynomial f v) = 0} :=
  Nat.card_congr <| Equiv.subtypeEquivRight fun t => by
    rw [← bivariateEval_equiv, planeSectionPolynomial, AlgEquiv.apply_symm_apply]

lemma planeSectionPoints_card_le_square {K σ : Type*} [CommRing K] [Fintype K]
    (f : MvPolynomial σ K) (v : PlaneParameters σ → K) :
    Nat.card (PlaneSectionPoints f v) ≤ Fintype.card K ^ 2 := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
    Nat.card_le_card_of_injective (fun t : PlaneSectionPoints f v => t.1) Subtype.val_injective

lemma planeSectionPoints_card_le_degree_mul_card {K σ : Type*} [Field K] [Fintype K]
    (f : MvPolynomial σ K) (v : PlaneParameters σ → K) (hv : universalPlaneSection f v ≠ 0) :
    Nat.card (PlaneSectionPoints f v) ≤ f.totalDegree * Fintype.card K := by
  have hg : planeSectionPolynomial f v ≠ 0 := fun hz => hv <| by
    simpa only [planeSectionPolynomial, AlgEquiv.apply_symm_apply, map_zero] using congrArg (bivariatePolynomialEquiv K) hz
  rw [planeSectionPoints_card_eq]
  have h := finite_field_polynomial_zeros_card (planeSectionPolynomial f v) hg
  simp only [Fintype.card_fin, Nat.reduceSub, pow_one] at h
  exact h.trans (Nat.mul_le_mul_right _ (planeSectionPolynomial_totalDegree f v))

lemma planeSectionPoints_card_le_add_mul_sqrt {σ : Type*}
    (p : ℕ) [Fact p.Prime] (f : MvPolynomial σ (ZMod p)) (v : PlaneParameters σ → ZMod p)
    (hir : Irreducible (bivariateMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) (universalPlaneSection f v)))
    (hsize : stepanovThreshold (f.totalDegree : ℝ) < p) :
    (Nat.card (PlaneSectionPoints f v) : ℝ) ≤ p + planeResidueConstant * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p := by
  classical
  let g := planeSectionPolynomial f v
  have hg : Irreducible g := mvPolynomial_irreducible_of_field_map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) g <|
    (MulEquiv.irreducible_iff (f := bivariatePolynomialEquiv (AlgebraicClosure (ZMod p)))).mp <| by
      rw [← bivariatePolynomialEquiv_map]; simpa only [g, planeSectionPolynomial, AlgEquiv.apply_symm_apply] using hir
  have hd : g.totalDegree ≤ f.totalDegree := planeSectionPolynomial_totalDegree f v
  let S := {t : Fin 2 → ZMod p // eval t g = 0}
  rw [planeSectionPoints_card_eq, Nat.card_eq_fintype_card]
  refine (plane_finite_field_card_bound p g hg (lt_of_le_of_lt (by gcongr) hsize)
    (fun t : S => t.1) Subtype.val_injective (fun t => t.2)).trans ?_
  have := planeResidueConstant_pos.le; gcongr

end
end CCDN
