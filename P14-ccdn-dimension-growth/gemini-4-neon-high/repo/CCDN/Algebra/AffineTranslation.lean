/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousChart
public import CCDN.Algebra.HomogeneousTranslation
public import CCDN.Algebra.OriginShift

/-! The affine translations underlying the homogeneous coordinate changes
preserve degree and irreducibility, over every coefficient field. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- The translation `X j ↦ X j + a j` of polynomials in `Fin n` variables, as an algebra
automorphism over `R`. -/
def affineTranslation (R : Type*) [CommRing R] {n : ℕ} (a : Fin n → R) :
    MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R :=
  originShiftEquiv a

/-- An affine translation of variables preserves and reflects irreducibility. -/
lemma affineTranslation_irreducible_iff {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) :
    Irreducible (affineTranslation R a f) ↔ Irreducible f :=
  MulEquiv.irreducible_iff (f := affineTranslation R a)

/-- An affine translation of variables does not increase the total degree. -/
lemma affineTranslation_totalDegree_le {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) :
    (affineTranslation R a f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm' => ?_
  change (aeval (fun j => X j + C (a j)) (monomial m (f.coeff m))).totalDegree ≤ _
  rw [aeval_monomial]
  refine ((totalDegree_mul _ _).trans ?_).trans (le_totalDegree hm')
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hh : (X j + C (a j) : MvPolynomial (Fin n) R).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (by simp)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m j) hh)

/-- An affine translation of variables preserves the total degree over a nontrivial ring. -/
lemma affineTranslation_totalDegree {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) :
    (affineTranslation R a f).totalDegree = f.totalDegree :=
  le_antisymm (affineTranslation_totalDegree_le a f) <| by
    have he : affineTranslation R (-a) (affineTranslation R a f) = f :=
      (affineTranslation R a).symm_apply_apply f
    simpa only [he] using affineTranslation_totalDegree_le (-a) (affineTranslation R a f)

/-- Affine translation commutes with mapping coefficients along a ring homomorphism `φ`, the
translation vector being mapped by `φ` as well. -/
lemma affineTranslation_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (a : Fin n → R) (f : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (affineTranslation R a f) =
      affineTranslation S (φ ∘ a) (MvPolynomial.map φ f) :=
  originShift_map φ a f

/-- Dehomogenizing at `X 0` intertwines the homogeneous translation
`Xⱼ₊₁ ↦ Xⱼ₊₁ + aⱼ X₀` with the affine translation `Xⱼ ↦ Xⱼ + aⱼ`. -/
lemma affineChart_homogeneousTranslation {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (f : MvPolynomial (Fin (n + 1)) R) :
    affineChart n (homogeneousTranslation R a f) = affineTranslation R a (affineChart n f) :=
  RingHom.congr_fun (show (affineChart n).comp (homogeneousTranslation R a).toRingHom =
      (affineTranslation R a).toRingHom.comp (affineChart n) from
    MvPolynomial.ringHom_ext (fun _ => by simp [affineChart, homogeneousTranslation,
        homogeneousTranslationHom, affineTranslation])
      (Fin.cases (by simp [affineChart, homogeneousTranslation, homogeneousTranslationHom,
          affineTranslation])
        fun _ => by simp [affineChart, homogeneousTranslation, homogeneousTranslationHom,
          affineTranslation])) f

end
end CCDN
