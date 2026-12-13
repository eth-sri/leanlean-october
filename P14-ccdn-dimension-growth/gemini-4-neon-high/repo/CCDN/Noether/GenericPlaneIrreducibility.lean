/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.ClosedFormBaseChange
public import CCDN.Noether.GenericPlaneStretch
import CCDN.Algebra.PolynomialPrimeLocalization
import CCDN.Noether.ShearNormalization

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def genericPlaneCoefficients (K σ : Type*) [Field K] :
    MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
  aeval (fun i => Polynomial.C (X i) * Polynomial.X)

def genericPlanePolynomial {K σ : Type*} [Field K] (f : MvPolynomial (Option σ) K) :
    Polynomial (Polynomial (MvPolynomial σ K)) :=
  Polynomial.map (genericPlaneCoefficients K σ).toRingHom (optionEquivLeft K σ f)

lemma genericPlanePolynomial_monic {K σ : Type*} [Field K]
    (f : MvPolynomial (Option σ) K) (hf : (optionEquivLeft K σ f).Monic) :
    (genericPlanePolynomial f).Monic := hf.map _

lemma genericPlanePolynomial_natDegree {K σ : Type*} [Field K]
    (f : MvPolynomial (Option σ) K) (hf : (optionEquivLeft K σ f).Monic) :
    (genericPlanePolynomial f).natDegree = (optionEquivLeft K σ f).natDegree := hf.natDegree_map _

theorem genericPlanePolynomial_irreducible_fraction_slopes
    {K F σ : Type*} [Field K] [Field F] [Algebra (MvPolynomial σ K) F]
    [IsFractionRing (MvPolynomial σ K) F] (f : MvPolynomial (Option σ) K) (hf : Irreducible f)
    (hd : 0 < f.totalDegree) (hm : (optionEquivLeft K σ f).Monic)
    (hx : 0 < (optionEquivLeft K σ f).natDegree) :
    Irreducible (bivariateMap (algebraMap (MvPolynomial σ K) F) (genericPlanePolynomial f)) := by
  let e : MvPolynomial σ (MvPolynomial Unit K) ≃ₐ[K] Polynomial (MvPolynomial σ K) :=
    (commAlgEquiv K σ Unit).trans ((uniqueAlgEquiv (MvPolynomial σ K) Unit).restrictScalars K)
  have hstr : Polynomial.map e.toRingHom (genericPlaneStretch f) = genericPlanePolynomial f := by
    have he : e.toRingHom.comp (genericStretchCoefficients K σ).toRingHom = (genericPlaneCoefficients K σ).toRingHom :=
      MvPolynomial.ringHom_ext (fun _ => by simp [e, genericStretchCoefficients, genericPlaneCoefficients])
        (fun _ => by simp [e, genericStretchCoefficients, genericPlaneCoefficients])
    simp only [genericPlaneStretch, genericPlanePolynomial, Polynomial.map_map, he]
  let R := MvPolynomial σ K; let g := (bivariatePolynomialEquiv R).symm (genericPlanePolynomial f)
  have hg : Irreducible g := (MulEquiv.irreducible_iff (f := (bivariatePolynomialEquiv R).symm)).mpr
    (hstr ▸ (MulEquiv.irreducible_iff (f := Polynomial.mapAlgEquiv e)).mpr (genericPlaneStretch_irreducible f hf hd hm))
  have hgdeg : 0 < g.totalDegree := hx.trans_le (genericPlanePolynomial_natDegree f hm ▸ bivariate_natDegree_le_totalDegree _)
  have hp := prime_mvPolynomial_map_localization (S := F) (nonZeroDivisors R) le_rfl g hg.prime hgdeg
  have he := (MulEquiv.irreducible_iff (f := bivariatePolynomialEquiv F)).mpr hp.irreducible
  rw [← bivariatePolynomialEquiv_map] at he; simpa only [g, AlgEquiv.apply_symm_apply] using he

end
end CCDN
