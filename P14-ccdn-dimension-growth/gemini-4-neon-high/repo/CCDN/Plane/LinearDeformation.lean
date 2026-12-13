/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! Constant and first coefficients of a plane equation under a linear one-parameter displacement. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def planeLinearDeformation {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (a : Fin 2 → A) (k : Fin 2) (w : A) : MvPolynomial (Fin 2) K →ₐ[K] Polynomial A :=
  aeval fun j => Polynomial.C (a j) + if j = k then Polynomial.X * Polynomial.C w else 0

lemma planeLinearDeformation_coeff_zero {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (a : Fin 2 → A) (k : Fin 2) (w : A) (f : MvPolynomial (Fin 2) K) :
    (planeLinearDeformation a k w f).coeff 0 = aeval a f := by
  have hC (c : K) : planeLinearDeformation a k w (C c) = Polynomial.C (algebraMap K A c) :=
    (planeLinearDeformation a k w).commutes c
  have hX (j : Fin 2) : (planeLinearDeformation (K := K) a k w (X j)).coeff 0 = a j := by
    fin_cases j <;> fin_cases k <;> simp [planeLinearDeformation]
  induction f using MvPolynomial.induction_on with
  | C c => simp only [hC, Polynomial.coeff_C_zero, aeval_C]
  | add f g hf hg => simp only [map_add, Polynomial.coeff_add, hf, hg]
  | mul_X f j hf => simp only [map_mul, Polynomial.mul_coeff_zero, hf, hX, aeval_X]

lemma planeLinearDeformation_coeff_one {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (a : Fin 2 → A) (k : Fin 2) (w : A) (f : MvPolynomial (Fin 2) K) :
    (planeLinearDeformation a k w f).coeff 1 = aeval a (pderiv k f) * w := by
  have hC (c : K) : planeLinearDeformation a k w (C c) = Polynomial.C (algebraMap K A c) :=
    (planeLinearDeformation a k w).commutes c
  have hchain (g : MvPolynomial (Fin 2) K) :
      (planeLinearDeformation a k w g).coeff 1 =
        (planeLinearDeformation a k w (pderiv 0 g)).coeff 0 * (planeLinearDeformation (K := K) a k w (X 0)).coeff 1 +
        (planeLinearDeformation a k w (pderiv 1 g)).coeff 0 * (planeLinearDeformation (K := K) a k w (X 1)).coeff 1 := by
    induction g using MvPolynomial.induction_on with
    | C c => simp [hC]
    | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]; ring
    | mul_X p j hp =>
      fin_cases j <;> simp [map_mul, Derivation.leibniz, smul_eq_mul, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one, hp] <;> ring
  rw [hchain, planeLinearDeformation_coeff_zero, planeLinearDeformation_coeff_zero]
  fin_cases k <;> simp [planeLinearDeformation, Polynomial.mul_coeff_one]

end
end CCDN
