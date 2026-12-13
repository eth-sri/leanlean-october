/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.EulerClosedFormRank
import CCDN.Noether.BivariateFactorForms
import CCDN.Noether.ClosedFormScaling
import CCDN.Noether.EulerPairRange

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial

def eulerFactorPair {R : Type*} [CommRing R] (a b : ℕ) (g h : R[X][X]) : R[X][X] × R[X][X] :=
  ((b : R) • (h * g.derivative) - (a : R) • (g * h.derivative),
   (b : R) • (h * (bivariateCoefficientDerivative R) g) -
     (a : R) • (g * (bivariateCoefficientDerivative R) h))

theorem exists_eulerFactorKernel {F : Type*} [Field F]
    (k a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = k + 2)
    (g h : F[X][X]) (hg : bivariateTotalDegree g ≤ a) (hh : bivariateTotalDegree h ≤ b)
    (hne : eulerFactorPair a b g h ≠ 0) :
    ∃ u : EulerPairSpace F k, u ≠ 0 ∧ eulerClosedFormOperator k (g * h) u = 0 := by
  have hsub (p q : F[X][X]) : bivariateTotalDegree (p - q) ≤ max (bivariateTotalDegree p) (bivariateTotalDegree q) := by
    unfold bivariateTotalDegree; rw [map_sub]; exact MvPolynomial.totalDegree_sub _ _
  have hpart (s t : F[X][X]) (c e : ℕ) (hc : 0 < c) (hs : bivariateTotalDegree s ≤ c)
      (ht : bivariateTotalDegree t ≤ e) (hce : c + e = k + 2) :
      bivariateTotalDegree (t * s.derivative) ≤ k + 1 ∧
        bivariateTotalDegree (t * (bivariateCoefficientDerivative F) s) ≤ k + 1 :=
    ⟨by have := bivariateTotalDegree_mul_le t s.derivative; have := bivariateTotalDegree_outerDerivative_le s; omega,
     by have := bivariateTotalDegree_mul_le t ((bivariateCoefficientDerivative F) s); have := bivariateTotalDegree_innerDerivative_le s; omega⟩
  have hdef (d : ℕ) (hd : 0 < d) (f : F[X][X]) (hf : bivariateTotalDegree f ≤ d) :
      bivariateTotalDegree (bivariateEulerContraction F (f.derivative, (bivariateCoefficientDerivative F) f) - (d : F) • f) ≤ d - 1 :=
    (bivariateTotalDegree_le_iff _ _).mpr fun i j hij => by
      have hcg : (((bivariateEulerContraction F (f.derivative, (bivariateCoefficientDerivative F) f)).coeff i).coeff j) =
          ((i + j : ℕ) : F) * (f.coeff i).coeff j := by
        change ((X * f.derivative + C X * (bivariateCoefficientDerivative F) f).coeff i).coeff j = _
        cases i with
        | zero =>
          simp only [coeff_add, coeff_X_mul_zero, zero_add, coeff_C_mul, coeff_bivariateCoefficientDerivative]
          cases j with | zero => simp | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
        | succ i =>
          rw [coeff_add, coeff_X_mul, coeff_derivative, coeff_C_mul, coeff_add, coeff_bivariateCoefficientDerivative,
            show (i : F[X]) + 1 = C ((i : F) + 1) by simp, coeff_mul_C]
          cases j with | zero => simp [mul_comm] | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
      rw [coeff_sub, coeff_sub, hcg, coeff_smul, coeff_smul, smul_eq_mul] at hij
      have hc : (f.coeff i).coeff j ≠ 0 := fun hz => by simp [hz] at hij
      have := (bivariateTotalDegree_coeff_le f i j hc).trans hf
      have : i + j ≠ d := fun he => hij (by rw [he, sub_self])
      omega
  obtain ⟨hgp, hgq⟩ := hpart g h a b ha hg hh hab
  obtain ⟨hhp, hhq⟩ := hpart h g b a hb hh hg (by omega)
  have he : bivariateTotalDegree (bivariateEulerContraction F (eulerFactorPair a b g h)) ≤ k + 1 := by
    rw [show bivariateEulerContraction F (eulerFactorPair a b g h) =
        (b : F) • (h * (bivariateEulerContraction F (g.derivative, (bivariateCoefficientDerivative F) g) - (a : F) • g)) -
        (a : F) • (g * (bivariateEulerContraction F (h.derivative, (bivariateCoefficientDerivative F) h) - (b : F) • h)) by
      simp only [eulerFactorPair, bivariateEulerContraction, LinearMap.coe_mk, AddHom.coe_mk,
        bivariate_smul_eq_constant_mul]; ring]
    exact (hsub _ _).trans (max_le
      ((bivariateTotalDegree_smul_le _ _).trans ((bivariateTotalDegree_mul_le _ _).trans (by have := hdef a ha g hg; omega)))
      ((bivariateTotalDegree_smul_le _ _).trans ((bivariateTotalDegree_mul_le _ _).trans (by have := hdef b hb h hh; omega))))
  obtain ⟨u, hu⟩ := exists_eulerBivariatePair k _ _
    ((hsub _ _).trans (max_le ((bivariateTotalDegree_smul_le _ _).trans hgp) ((bivariateTotalDegree_smul_le _ _).trans hhp)))
    ((hsub _ _).trans (max_le ((bivariateTotalDegree_smul_le _ _).trans hgq) ((bivariateTotalDegree_smul_le _ _).trans hhq))) he
  refine ⟨u, fun hz => hne (by rw [hz, map_zero] at hu; exact hu.symm), ?_⟩
  change closedFormOperator (g * h) (eulerBivariatePair F k u) = 0
  rw [hu]
  change closedFormOperator (g * h) ((b : F) • (h * g.derivative, h * (bivariateCoefficientDerivative F) g) -
    (a : F) • (g * h.derivative, g * (bivariateCoefficientDerivative F) h)) = 0
  rw [map_sub, map_smul, map_smul,
    show closedFormOperator (g * h) (h * g.derivative, h * (bivariateCoefficientDerivative F) g) = 0 by
      change _ - _ - _ + _ = (0 : F[X][X]); linear_combination bivariate_factor_closed_form g h,
    show closedFormOperator (g * h) (g * h.derivative, g * (bivariateCoefficientDerivative F) h) = 0 by
      rw [mul_comm g h]; change _ - _ - _ + _ = (0 : F[X][X]); linear_combination bivariate_factor_closed_form h g,
    smul_zero, smul_zero, sub_self]

end
end CCDN
