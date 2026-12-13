/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Module

def polynomialCoefficientLinear {R A B σ : Type*} [CommSemiring R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₗ[R] B) :
    MvPolynomial σ A →ₗ[R] MvPolynomial σ B :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap φ ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp] lemma polynomialCoefficientLinear_coeff {R A B σ : Type*}
    [CommSemiring R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₗ[R] B) (f : MvPolynomial σ A) (e : σ →₀ ℕ) :
    (polynomialCoefficientLinear φ f).coeff e = φ (f.coeff e) := rfl

@[simp] lemma polynomialCoefficientLinear_C {R A B σ : Type*}
    [CommSemiring R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₗ[R] B) (a : A) : polynomialCoefficientLinear (σ := σ) φ (C a) = C (φ a) := by
  classical ext e; simp only [polynomialCoefficientLinear_coeff, coeff_C]; split_ifs <;> simp

lemma polynomialCoefficientLinear_mul_compatible {R A B σ : Type*}
    [CommSemiring R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₗ[R] B) (θ : B →+* A) (hφ : ∀ a b, φ (a * θ b) = φ a * b)
    (f : MvPolynomial σ A) (g : MvPolynomial σ B) :
    polynomialCoefficientLinear φ (f * map θ g) = polynomialCoefficientLinear φ f * g := by
  classical
  ext e; rw [polynomialCoefficientLinear_coeff, coeff_mul, coeff_mul, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [coeff_map, polynomialCoefficientLinear_coeff, hφ]

lemma polynomialCoefficientLinear_mul_map {K L σ : Type*} [Field K] [Field L] [Algebra K L]
    (φ : L →ₗ[K] K) (f : MvPolynomial σ L) (g : MvPolynomial σ K) :
    polynomialCoefficientLinear φ (f * map (algebraMap K L) g) = polynomialCoefficientLinear φ f * g :=
  polynomialCoefficientLinear_mul_compatible φ (algebraMap K L)
    (fun a b => by simpa only [Algebra.smul_def, smul_eq_mul, mul_comm, Algebra.algebraMap_self, RingHom.id_apply] using φ.map_smul b a) f g

lemma polynomialCoefficientLinear_totalDegree_le {R A B σ : Type*}
    [CommSemiring R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₗ[R] B) (f : MvPolynomial σ A) :
    (polynomialCoefficientLinear φ f).totalDegree ≤ f.totalDegree := by
  classical
  refine Finset.sup_le fun m hm => le_totalDegree (mem_support_iff.mpr fun hz => ?_)
  rw [mem_support_iff, polynomialCoefficientLinear_coeff, hz, map_zero] at hm; exact hm rfl

lemma polynomialCoefficientLinear_eval {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    (φ : K →ₗ[k] k) (f : MvPolynomial σ K) (x : σ → k) :
    eval x (polynomialCoefficientLinear φ f) = φ (eval (algebraMap k K ∘ x) f) := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hf hg => simp only [map_add, hf, hg]
  | mul_X _ j hf =>
    rw [show (X j : MvPolynomial σ K) = map (algebraMap k K) (X j) by simp, polynomialCoefficientLinear_mul_map, map_X]
    simp only [map_mul, eval_X, hf, Function.comp_apply]
    rw [mul_comm _ (algebraMap k K (x j)), ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]

theorem exists_nonzero_polynomial_linear_descent {k K : Type*} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (f : MvPolynomial (Fin n) K) (hf : f ≠ 0) :
    ∃ g : MvPolynomial (Fin n) k, g ≠ 0 ∧ g.totalDegree ≤ f.totalDegree ∧
      ∀ x : Fin n → k, eval (algebraMap k K ∘ x) f = 0 → eval x g = 0 := by
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hf
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hm
  exact ⟨polynomialCoefficientLinear φ f,
    fun he => hφ (by simpa [he] using (polynomialCoefficientLinear_coeff φ f m).symm),
    polynomialCoefficientLinear_totalDegree_le φ f,
    fun x hx => by rw [polynomialCoefficientLinear_eval, hx, map_zero]⟩

end
end CCDN
