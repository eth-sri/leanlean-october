/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.Box
public import CCDN.Height.PrimitiveIntegerPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def homogeneousTranslationHom (R : Type*) [CommRing R] {n : ℕ} (a : Fin n → R) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  aeval (Fin.cons (X 0) (fun j => X j.succ + C (a j) * X 0))

lemma homogeneousTranslationHom_comp {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) :
    (homogeneousTranslationHom R a).comp (homogeneousTranslationHom R b) =
      homogeneousTranslationHom R (a + b) :=
  MvPolynomial.algHom_ext (Fin.cases (by simp [homogeneousTranslationHom]) fun _ => by
    simp only [homogeneousTranslationHom, AlgHom.comp_apply, aeval_X, Fin.cons_succ,
      map_add, map_mul, aeval_C, Fin.cons_zero, Pi.add_apply, algebraMap_eq]; ring)

@[simp] lemma homogeneousTranslationHom_zero (R : Type*) [CommRing R] (n : ℕ) :
    homogeneousTranslationHom R (0 : Fin n → R) = AlgHom.id R _ :=
  MvPolynomial.algHom_ext fun i => by refine Fin.cases ?_ (fun _ => ?_) i <;> simp [homogeneousTranslationHom]

def homogeneousTranslation (R : Type*) [CommRing R] {n : ℕ} (a : Fin n → R) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  AlgEquiv.ofAlgHom (homogeneousTranslationHom R a) (homogeneousTranslationHom R (-a))
    (by rw [homogeneousTranslationHom_comp, add_neg_cancel, homogeneousTranslationHom_zero])
    (by rw [homogeneousTranslationHom_comp, neg_add_cancel, homogeneousTranslationHom_zero])

lemma homogeneousTranslation_homogeneous {R : Type*} [CommRing R] {n d : ℕ}
    (a : Fin n → R) {f : MvPolynomial (Fin (n + 1)) R} (hf : f.IsHomogeneous d) :
    (homogeneousTranslation R a f).IsHomogeneous d := by
  change (aeval (Fin.cons (X 0) (fun j => X j.succ + C (a j) * X 0)) f).IsHomogeneous d
  simpa only [one_mul] using hf.aeval (Fin.cons (X 0) (fun j => X j.succ + C (a j) * X 0))
    (Fin.cases (isHomogeneous_X R (0 : Fin (n + 1))) fun j =>
      (isHomogeneous_X R j.succ).add ((isHomogeneous_X R (0 : Fin (n + 1))).C_mul (a j)))

lemma PrimitiveIntegerPolynomial.translate_homogeneous {n : ℕ} (a : Fin n → ℤ)
    {f : MvPolynomial (Fin (n + 1)) ℤ} (hf : PrimitiveIntegerPolynomial f) :
    PrimitiveIntegerPolynomial (homogeneousTranslation ℤ a f) := fun c hc => by
  have he := map_dvd (homogeneousTranslation ℤ a).symm.toRingHom ((C_dvd_iff_dvd_coeff c _).mpr hc)
  change (homogeneousTranslation ℤ a).symm (algebraMap ℤ _ c) ∣
    (homogeneousTranslation ℤ a).symm (homogeneousTranslation ℤ a f) at he
  rw [(homogeneousTranslation ℤ a).symm.commutes c, AlgEquiv.symm_apply_apply] at he
  exact hf c ((C_dvd_iff_dvd_coeff c f).mp he)

lemma homogeneousTranslation_eval {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (f : MvPolynomial (Fin (n + 1)) R) (x : Fin (n + 1) → R) :
    eval x (homogeneousTranslation R a f) = eval (Fin.cons (x 0) (fun j => x j.succ + a j * x 0)) f := by
  change eval x (eval₂ C (Fin.cons (X 0) (fun j => X j.succ + C (a j) * X 0)) f) = _
  rw [← eval_assoc]; congr 2; funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp

lemma homogeneousTranslation_eval_chart {R : Type*} [CommRing R] {n : ℕ}
    (a z : Fin n → R) (f : MvPolynomial (Fin (n + 1)) R) :
    eval (Fin.cons 1 z) (homogeneousTranslation R a f) = eval (Fin.cons 1 (z + a)) f := by
  rw [homogeneousTranslation_eval]; simp only [Fin.cons_zero, Fin.cons_succ, mul_one]; rfl

lemma homogeneousTranslation_integer_point_box {n : ℕ} {B : ℝ} {d : ℕ}
    (hB : 1 ≤ B) (a z : Fin n → ℤ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ d)
    (hz : InBox z B) (j : Fin n) : |((z j - a j : ℤ) : ℝ)| ≤ ((d : ℝ) + 1) * B := by
  rw [Int.cast_sub]
  have ha0 : (0 : ℝ) ≤ a j := by exact_mod_cast (ha j).1
  have had : (a j : ℝ) ≤ d := by exact_mod_cast (ha j).2
  have h := abs_sub_le (z j : ℝ) 0 (a j : ℝ)
  simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg ha0] at h
  nlinarith [hz j, show (0 : ℝ) ≤ d by positivity]

end
end CCDN
