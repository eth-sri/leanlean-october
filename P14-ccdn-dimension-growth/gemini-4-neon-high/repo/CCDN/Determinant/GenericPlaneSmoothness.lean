/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.BivariateTotalDegree
public import CCDN.Noether.GenericPlaneIrreducibility
import CCDN.Noether.ShearNormalization

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def genericPlaneMap (K F σ : Type*) [Field K] [Field F]
    [Algebra K F] [Algebra (MvPolynomial σ K) F] :
    MvPolynomial (Option σ) K →ₐ[K] MvPolynomial (Fin 2) F :=
  aeval (fun i => Option.elim i (X 0) (fun j => C (algebraMap (MvPolynomial σ K) F (X j)) * X 1))

lemma genericPlaneMap_bivariate {K F σ : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (MvPolynomial σ K) F]
    [IsScalarTower K (MvPolynomial σ K) F]
    (f : MvPolynomial (Option σ) K) :
    bivariatePolynomialEquiv F (genericPlaneMap K F σ f) =
      bivariateMap (algebraMap (MvPolynomial σ K) F) (genericPlanePolynomial f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [genericPlaneMap, genericPlanePolynomial, genericPlaneCoefficients, bivariateMap, bivariatePolynomialEquiv_C]
    exact IsScalarTower.algebraMap_apply K (MvPolynomial σ K) F a
  | add _ _ hf hg => simp only [map_add, hf, hg, genericPlanePolynomial, Polynomial.map_add]
  | mul_X _ i hf =>
    cases i <;> simp [genericPlaneMap, genericPlanePolynomial, genericPlaneCoefficients,
      bivariateMap, bivariatePolynomialEquiv_X_zero, bivariatePolynomialEquiv_X_one, bivariatePolynomialEquiv_C] at hf ⊢
    all_goals simp only [hf, true_or]

lemma genericPlaneMap_eval_zero {K F σ : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (MvPolynomial σ K) F]
    (f : MvPolynomial (Option σ) K) :
    eval (0 : Fin 2 → F) (genericPlaneMap K F σ f) =
      algebraMap K F (eval (0 : Option σ → K) f) :=
  RingHom.congr_fun (MvPolynomial.ringHom_ext
    (f := (eval (0 : Fin 2 → F)).comp (genericPlaneMap K F σ).toRingHom)
    (g := (algebraMap K F).comp (eval (0 : Option σ → K)))
    (fun _ => by simp [genericPlaneMap])
    (fun i => by cases i <;> simp [genericPlaneMap])) f

lemma genericPlaneMap_pderiv {K F σ : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (MvPolynomial σ K) F]
    (f : MvPolynomial (Option σ) K) :
    pderiv 0 (genericPlaneMap K F σ f) = genericPlaneMap K F σ (pderiv none f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C _ => simp [genericPlaneMap]
  | add _ _ hf hg => simp only [map_add, hf, hg]
  | mul_X _ i hf =>
    cases i <;> simp [genericPlaneMap, pderiv_X] at hf ⊢
    all_goals simp only [hf, true_or]

theorem genericPlaneMap_irreducible
    {K F σ : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (MvPolynomial σ K) F]
    [IsScalarTower K (MvPolynomial σ K) F] [IsFractionRing (MvPolynomial σ K) F]
    (f : MvPolynomial (Option σ) K) (hf : Irreducible f)
    (hd : 0 < f.totalDegree) (hm : (optionEquivLeft K σ f).Monic)
    (hx : 0 < (optionEquivLeft K σ f).natDegree) :
    Irreducible (genericPlaneMap K F σ f) :=
  (MulEquiv.irreducible_iff (f := bivariatePolynomialEquiv F)).mp (by
    rw [genericPlaneMap_bivariate]
    exact genericPlanePolynomial_irreducible_fraction_slopes f hf hd hm hx)

end
end CCDN
