/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
import CCDN.Algebra.PolynomialPrimeLocalization
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Monic

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def variableScaleEquiv (K σ : Type*) [Field K] (a : K) (ha : a ≠ 0) :
    MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom (aeval (fun i => C a * X i)) (aeval (fun i => C a⁻¹ * X i))
    (MvPolynomial.algHom_ext fun i => by
      simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul])
    (MvPolynomial.algHom_ext fun i => by
      simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul])

@[simp] lemma variableScaleEquiv_X {K σ : Type*} [Field K] (a : K) (ha : a ≠ 0) (i : σ) :
    variableScaleEquiv K σ a ha (X i) = C a * X i := by simp [variableScaleEquiv]

def genericStretchCoefficients (K σ : Type*) [Field K] :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ (MvPolynomial Unit K) :=
  aeval (fun i => C (X ()) * X i)

def genericPlaneStretch {K σ : Type*} [Field K] (f : MvPolynomial (Option σ) K) :
    Polynomial (MvPolynomial σ (MvPolynomial Unit K)) :=
  Polynomial.map (genericStretchCoefficients K σ).toRingHom (optionEquivLeft K σ f)

theorem genericPlaneStretch_irreducible {K σ : Type*} [Field K]
    (f : MvPolynomial (Option σ) K) (hf : Irreducible f)
    (hd : 0 < f.totalDegree) (hm : (optionEquivLeft K σ f).Monic) :
    Irreducible (genericPlaneStretch f) := by
  let R := MvPolynomial Unit K; let F := FractionRing R
  let ι : R →+* F := algebraMap R F; let κ : K →+* F := ι.comp C; let y : F := ι (X ())
  have hy : y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (X_ne_zero ())
  have hi : Irreducible (Polynomial.map (variableScaleEquiv F σ y hy).toRingHom
      (optionEquivLeft F σ (MvPolynomial.map κ f))) :=
    (MulEquiv.irreducible_iff (f := Polynomial.mapAlgEquiv (variableScaleEquiv F σ y hy))).mpr
      ((MulEquiv.irreducible_iff (f := optionEquivLeft F σ)).mpr
        (irreducible_mvPolynomial_map_fraction_parameters f hf hd))
  have hopt : optionEquivLeft F σ (MvPolynomial.map κ f) =
      Polynomial.map (MvPolynomial.map κ) (optionEquivLeft K σ f) :=
    RingHom.congr_fun (show (optionEquivLeft F σ).toRingHom.comp (MvPolynomial.map κ) =
        (Polynomial.mapRingHom (MvPolynomial.map κ)).comp (optionEquivLeft K σ).toRingHom from
      MvPolynomial.ringHom_ext (fun _ => by simp) (fun i => by cases i <;> simp [optionEquivLeft_apply])) f
  have he : (MvPolynomial.map ι).comp (genericStretchCoefficients K σ).toRingHom =
      (variableScaleEquiv F σ y hy).toRingHom.comp (MvPolynomial.map κ) :=
    MvPolynomial.ringHom_ext (fun _ => by simp [genericStretchCoefficients, κ, ι, variableScaleEquiv])
      (fun _ => by simp [genericStretchCoefficients, y, variableScaleEquiv])
  rw [hopt, Polynomial.map_map] at hi
  exact Polynomial.Monic.irreducible_of_irreducible_map (MvPolynomial.map ι) (genericPlaneStretch f) (hm.map _)
    (by simpa only [genericPlaneStretch, Polynomial.map_map, he] using hi)

end
end CCDN
