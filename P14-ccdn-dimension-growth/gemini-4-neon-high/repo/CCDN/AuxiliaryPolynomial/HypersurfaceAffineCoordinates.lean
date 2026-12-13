/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.OriginShift
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Tactic.LinearCombination
import CCDN.Determinant.PlaneMultiplicity
import CCDN.ForMathlib.MvPolynomialDerivative

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def directionCoordinatesHom {K σ : Type*} [Field K] (b : Option σ → K) :
    MvPolynomial (Option σ) K →ₐ[K] MvPolynomial (Option σ) K :=
  aeval (fun i => C (b i) * X none + Option.elim i 0 (fun j => X (some j)))

def directionCoordinatesInv {K σ : Type*} [Field K] (b : Option σ → K) :
    MvPolynomial (Option σ) K →ₐ[K] MvPolynomial (Option σ) K :=
  aeval (fun i => Option.elim i (C (b none)⁻¹ * X none)
    (fun j => X (some j) - C (b (some j)) * C (b none)⁻¹ * X none))

def directionCoordinates {K σ : Type*} [Field K] (b : Option σ → K) (hb : b none ≠ 0) :
    MvPolynomial (Option σ) K ≃ₐ[K] MvPolynomial (Option σ) K := by
  have hu : (C (b none)⁻¹ : MvPolynomial (Option σ) K) * C (b none) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hb, map_one]
  refine AlgEquiv.ofAlgHom (directionCoordinatesHom b) (directionCoordinatesInv b)
    (algHom_ext fun i => ?_) (algHom_ext fun i => ?_)
  · cases i <;>
      simp only [directionCoordinatesHom, directionCoordinatesInv, AlgHom.comp_apply,
        aeval_X, Option.elim_none, Option.elim_some, map_sub, map_mul, aeval_C,
        algebraMap_eq, add_zero, AlgHom.id_apply]
    · linear_combination X (none : Option σ) * hu
    · linear_combination -C (b (some _)) * X (none : Option σ) * hu
  · cases i <;>
      simp only [directionCoordinatesHom, directionCoordinatesInv, AlgHom.comp_apply,
        aeval_X, Option.elim_none, Option.elim_some, map_add, map_mul, aeval_C,
        algebraMap_eq, add_zero, AlgHom.id_apply]
    · linear_combination X (none : Option σ) * hu
    · ring

def hypersurfaceAffineCoordinates {K σ : Type*} [Field K]
    (a b : Option σ → K) (hb : b none ≠ 0) :
    MvPolynomial (Option σ) K ≃ₐ[K] MvPolynomial (Option σ) K :=
  (originShiftEquiv a).trans (directionCoordinates b hb)

lemma hypersurfaceAffineCoordinates_X {K σ : Type*} [Field K]
    (a b : Option σ → K) (hb : b none ≠ 0) (i : Option σ) :
    hypersurfaceAffineCoordinates a b hb (X i) =
      C (a i) + C (b i) * X none + Option.elim i 0 (fun j => X (some j)) := by
  simp [hypersurfaceAffineCoordinates, directionCoordinates, directionCoordinatesHom]; ring

lemma hypersurfaceAffineCoordinates_totalDegree_le {K σ : Type*} [Field K]
    (a b : Option σ → K) (hb : b none ≠ 0) (f : MvPolynomial (Option σ) K) :
    (hypersurfaceAffineCoordinates a b hb f).totalDegree ≤ f.totalDegree := by
  have he : (hypersurfaceAffineCoordinates a b hb).toAlgHom =
      aeval (fun i => C (a i) + C (b i) * X none + Option.elim i 0 (fun j => X (some j))) :=
    algHom_ext fun i => by simpa only [AlgEquiv.coe_toAlgHom, aeval_X] using hypersurfaceAffineCoordinates_X a b hb i
  change ((hypersurfaceAffineCoordinates a b hb).toAlgHom f).totalDegree ≤ _
  rw [he]
  refine linear_eval₂_totalDegree_le _ _ (fun i => ?_) f
  cases i <;> refine (totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))) (by simp))

lemma hypersurfaceAffineCoordinates_eval_zero {K σ : Type*} [Field K]
    (a b : Option σ → K) (hb : b none ≠ 0) (f : MvPolynomial (Option σ) K) :
    eval (0 : Option σ → K) (hypersurfaceAffineCoordinates a b hb f) = eval a f :=
  RingHom.congr_fun (MvPolynomial.ringHom_ext
    (f := (eval (0 : Option σ → K)).comp (hypersurfaceAffineCoordinates a b hb).toRingHom) (g := eval a)
    (fun r => by change eval 0 (hypersurfaceAffineCoordinates a b hb (C r)) = _; rw [← algebraMap_eq, (hypersurfaceAffineCoordinates a b hb).commutes]; simp)
    (fun i => by change eval 0 (hypersurfaceAffineCoordinates a b hb (X i)) = _; rw [hypersurfaceAffineCoordinates_X]; cases i <;> simp)) f

lemma hypersurfaceAffineCoordinates_partial_zero {K σ : Type*} [Field K] [Fintype σ]
    (a b : Option σ → K) (hb : b none ≠ 0) (f : MvPolynomial (Option σ) K) :
    eval (0 : Option σ → K) (pderiv none (hypersurfaceAffineCoordinates a b hb f)) =
      ∑ i, eval a (pderiv i f) * b i := by
  change eval 0 (pderiv none ((hypersurfaceAffineCoordinates a b hb).toAlgHom f)) = _
  rw [MvPolynomial.pderiv_algHom, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, AlgEquiv.coe_toAlgHom, hypersurfaceAffineCoordinates_eval_zero, hypersurfaceAffineCoordinates_X]
  congr 1; cases i <;> simp

end
end CCDN
