/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.ConstantLeadingBadReduction
public import CCDN.Noether.LeadingDirection
public import CCDN.Noether.PlaneShear

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial

lemma bivariatePolynomialEquiv_X_zero {R : Type*} [CommRing R] :
    bivariatePolynomialEquiv R (MvPolynomial.X 0) = (X : R[X][X]) := by
  simp [bivariatePolynomialEquiv, MvPolynomial.finSuccEquiv_X_zero]

lemma bivariatePolynomialEquiv_X_one {R : Type*} [CommRing R] :
    bivariatePolynomialEquiv R (MvPolynomial.X 1) = (C X : R[X][X]) := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv R 1 (MvPolynomial.X (Fin.succ (0 : Fin 1)))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]; simp

lemma bivariatePolynomialEquiv_C {R : Type*} [CommRing R] (a : R) :
    bivariatePolynomialEquiv R (MvPolynomial.C a) = C (C a) :=
  (bivariatePolynomialEquiv R).commutes a

def bivariateShear (R : Type*) [CommRing R] (a : R) : R[X][X] ≃ₐ[R] R[X][X] :=
  (bivariatePolynomialEquiv R).symm.trans ((planeShear R a).trans (bivariatePolynomialEquiv R))

lemma bivariate_exponent_eq_iff (m : Fin 2 →₀ ℕ) (i j : ℕ) :
    Finsupp.cons i (Finsupp.single 0 j) = m ↔ m 0 = i ∧ m 1 = j :=
  ⟨fun h => ⟨by rw [← h]; simp, by rw [← h]; exact (Finsupp.cons_succ (0 : Fin 1) i (Finsupp.single 0 j)).trans Finsupp.single_eq_same⟩,
   fun ⟨h₀, h₁⟩ => by rw [← h₀, ← h₁, ← bivariate_exponent_eq m]⟩

lemma bivariateShear_irreducible_iff {R : Type*} [CommRing R]
    (a : R) (f : R[X][X]) : Irreducible (bivariateShear R a f) ↔ Irreducible f :=
  MulEquiv.irreducible_iff (f := bivariateShear R a)

theorem exists_bounded_full_outer_shear (f : ℤ[X][X]) (hf : f ≠ 0) :
    ∃ a : ℕ, a ≤ bivariateTotalDegree f ∧
      (bivariateShear ℤ (a : ℤ) f).natDegree = bivariateTotalDegree f ∧
      bivariateTotalDegree (bivariateShear ℤ (a : ℤ) f) = bivariateTotalDegree f := by
  classical
  obtain ⟨a, ha, he⟩ := exists_bounded_leading_direction f hf
  have htd : bivariateTotalDegree (bivariateShear ℤ (a : ℤ) f) = bivariateTotalDegree f := by
    unfold bivariateTotalDegree bivariateShear; simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    exact planeShear_totalDegree _ _
  refine ⟨a, ha, ?_, htd⟩
  let axis : MvPolynomial (Fin 2) ℤ →+* ℤ[X] := MvPolynomial.eval₂Hom C ![X, C (a : ℤ) * X]
  have haxis (g : MvPolynomial (Fin 2) ℤ) :
      axis g = Polynomial.map (Polynomial.evalRingHom 0) (bivariatePolynomialEquiv ℤ (planeShear ℤ (a : ℤ) g)) :=
    RingHom.congr_fun (show axis = (Polynomial.mapRingHom (Polynomial.evalRingHom (0 : ℤ))).comp
        ((bivariatePolynomialEquiv ℤ).toRingHom.comp (planeShear ℤ (a : ℤ)).toRingHom) from
      MvPolynomial.ringHom_ext
        (fun _ => by simp [axis, planeShear, planeShearHom])
        (fun i => by fin_cases i <;> simp [axis, planeShear, planeShearHom,
          bivariatePolynomialEquiv_X_zero, bivariatePolynomialEquiv_X_one])) g
  have hcoeff (g : MvPolynomial (Fin 2) ℤ) (d : ℕ) :
      (axis g).coeff d = (leadingDirectionPolynomial (bivariatePolynomialEquiv ℤ g) d).eval (a : ℤ) := by
    induction g using MvPolynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ => simp [leadingDirectionPolynomial, Finset.sum_add_distrib, h₁, h₂]
    | monomial m c =>
      have hm : axis (MvPolynomial.monomial m c) = monomial (m 0 + m 1) (c * (a : ℤ) ^ m 1) := by
        change MvPolynomial.eval₂Hom C ![X, C (a : ℤ) * X] (MvPolynomial.monomial m c) = _
        rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, map_mul, pow_add]; ring
      have hld : leadingDirectionPolynomial (bivariatePolynomialEquiv ℤ (MvPolynomial.monomial m c)) d =
          if m 0 + m 1 = d then monomial (m 1) c else 0 := by
        split_ifs with hsum <;> ext j
        · rw [leadingDirectionPolynomial_coeff, bivariatePolynomialEquiv_coeff, coeff_monomial]
          have hiff : m = Finsupp.cons (d - j) (Finsupp.single 0 j) ↔ m 1 = j := by rw [eq_comm, bivariate_exponent_eq_iff]; omega
          simp only [MvPolynomial.coeff_monomial, hiff]
          by_cases hj : m 1 = j
          · simp [hj, show j ≤ d by omega]
          · simp [hj]
        · rw [leadingDirectionPolynomial_coeff, bivariatePolynomialEquiv_coeff, coeff_zero]
          by_cases hj : j ≤ d
          · simp [MvPolynomial.coeff_monomial, hj, show m ≠ Finsupp.cons (d - j) (Finsupp.single 0 j) from fun h => by
              have := (bivariate_exponent_eq_iff m (d - j) j).mp h.symm; omega]
          · simp [hj]
      rw [hm, hld, coeff_monomial]; split_ifs <;> simp [eval_monomial]
  have hc : ((bivariateShear ℤ (a : ℤ) f).coeff (bivariateTotalDegree f)).coeff 0 ≠ 0 := by
    have h := congrArg (fun q : ℤ[X] => q.coeff (bivariateTotalDegree f)) (haxis ((bivariatePolynomialEquiv ℤ).symm f))
    rw [hcoeff, AlgEquiv.apply_symm_apply, coeff_map] at h
    change _ = Polynomial.eval 0 ((bivariateShear ℤ (a : ℤ) f).coeff (bivariateTotalDegree f)) at h
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h; exact h ▸ he
  have hlo : bivariateTotalDegree f ≤ (bivariateShear ℤ (a : ℤ) f).natDegree :=
    le_natDegree_of_ne_zero fun hz => hc (by rw [hz, coeff_zero])
  have hhi := htd ▸ bivariate_natDegree_le_totalDegree (bivariateShear ℤ (a : ℤ) f); omega

lemma bivariatePolynomialEquiv_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : MvPolynomial (Fin 2) R) :
    bivariateMap φ (bivariatePolynomialEquiv R f) = bivariatePolynomialEquiv S (MvPolynomial.map φ f) := by
  ext i j; simp only [bivariateMap_coeff, bivariatePolynomialEquiv_coeff, MvPolynomial.coeff_map]

lemma bivariateShear_equiv {R : Type*} [CommRing R] (a : R) (f : MvPolynomial (Fin 2) R) :
    bivariateShear R a (bivariatePolynomialEquiv R f) = bivariatePolynomialEquiv R (planeShear R a f) := by
  simp only [bivariateShear, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

lemma bivariateShear_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a : R) (f : R[X][X]) :
    bivariateMap φ (bivariateShear R a f) = bivariateShear S (φ a) (bivariateMap φ f) := by
  obtain ⟨g, rfl⟩ := (bivariatePolynomialEquiv R).surjective f
  simp only [bivariateShear_equiv, bivariatePolynomialEquiv_map, planeShear_map]

theorem bivariateBadReduction_shear_iff (a : ℤ) (f : ℤ[X][X]) (d p : ℕ) :
    BivariateBadReduction (bivariateShear ℤ a f) d p ↔ BivariateBadReduction f d p :=
  exists_congr fun hp => by
    let : Fact p.Prime := ⟨hp⟩
    dsimp only; rw [bivariateShear_map, bivariateShear_irreducible_iff,
      show bivariateTotalDegree (bivariateShear _ _ _) = bivariateTotalDegree _ by
        unfold bivariateTotalDegree bivariateShear; simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
        exact planeShear_totalDegree _ _]

end
end CCDN
