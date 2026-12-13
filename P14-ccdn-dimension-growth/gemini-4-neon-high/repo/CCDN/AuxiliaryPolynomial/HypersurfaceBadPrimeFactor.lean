/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.AuxiliaryPolynomial.DegreeBound
public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeCoordinates
import CCDN.ForMathlib.MvPolynomial

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma absolute_integer_polynomial_totalDegree_pos {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : AbsolutelyIrreducible f) :
    0 < f.totalDegree := by
  rw [← totalDegree_map_of_injective (Int.castRingHom (AlgebraicClosure ℚ)).injective_int f]
  exact totalDegree_pos_of_ne_zero_of_not_isUnit hf.ne_zero hf.not_isUnit

def badPrimeFactor {σ : Type*} (P : MvPolynomial σ ℤ → ℕ → Prop)
    (hP : ∀ f : MvPolynomial σ ℤ, AbsolutelyIrreducible f →
      {p : ℕ | stepanovThreshold f.totalDegree < p ∧ P f p}.Finite)
    (f : MvPolynomial σ ℤ) : ℝ := by
  classical
  exact if h : AbsolutelyIrreducible f then primeSetFactor (hP f h).toFinset else 0

section BadPrimeFactor

variable {σ : Type*} {P : MvPolynomial σ ℤ → ℕ → Prop}
  {hP : ∀ f : MvPolynomial σ ℤ, AbsolutelyIrreducible f →
    {p : ℕ | stepanovThreshold f.totalDegree < p ∧ P f p}.Finite}

lemma badPrimeFactor_nonneg (f : MvPolynomial σ ℤ) : 0 ≤ badPrimeFactor P hP f := by
  unfold badPrimeFactor; split <;> positivity

lemma badPrimeFactor_eq_zero {f : MvPolynomial σ ℤ} (hf : ¬ AbsolutelyIrreducible f) :
    badPrimeFactor P hP f = 0 := by
  simp only [badPrimeFactor, dite_eq_right hf]

lemma badPrimeFactor_eq_primeSetFactor {d : ℕ} {f : MvPolynomial σ ℤ}
    (hf : AbsolutelyIrreducible f) (hdegree : f.totalDegree = d) (bad : Finset ℕ)
    (hbad : ∀ p, p ∈ bad ↔ stepanovThreshold d < p ∧ P f p) :
    badPrimeFactor P hP f = primeSetFactor bad := by
  classical
  unfold badPrimeFactor; rw [dite_eq_left hf]; congr 1; ext p
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hdegree, hbad]

end BadPrimeFactor

def hypersurfaceBadPrimeFactor {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℤ) : ℝ :=
  badPrimeFactor HypersurfaceBadReduction
    (fun f h => finite_fin_hypersurface_bad_primes f h (absolute_integer_polynomial_totalDegree_pos f h)) f

lemma hypersurfaceBadPrimeFactor_nonneg {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℤ) :
    0 ≤ hypersurfaceBadPrimeFactor f := badPrimeFactor_nonneg f

lemma hypersurfaceBadPrimeFactor_eq_zero {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℤ)
    (hf : ¬ AbsolutelyIrreducible f) : hypersurfaceBadPrimeFactor f = 0 := badPrimeFactor_eq_zero hf

lemma hypersurfaceBadPrimeFactor_eq_exp {n d : ℕ} (f : MvPolynomial (Fin (n + 1)) ℤ)
    (hf : AbsolutelyIrreducible f) (hdegree : f.totalDegree = d) (bad : Finset ℕ)
    (hbad : ∀ p, p ∈ bad ↔ stepanovThreshold d < p ∧ HypersurfaceBadReduction f p) :
    hypersurfaceBadPrimeFactor f = primeSetFactor bad :=
  badPrimeFactor_eq_primeSetFactor hf hdegree bad hbad

theorem hypersurfaceBadPrimeFactor_le_height {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (H : ℝ) (hH : 1 ≤ H)
    (hcoeff : CoefficientHeightLE f H) :
    hypersurfaceBadPrimeFactor f ≤
      (Real.exp (2 * mertensError + 1) * hypersurfaceHeightConstant (n + 1)) *
        (1 + Real.log H / (f.totalDegree : ℝ) ^ 2) := by
  have hlog : 0 ≤ Real.log H := Real.log_nonneg hH
  have hc : 0 < hypersurfaceHeightConstant (n + 1) := zero_lt_one.trans_le (hypersurfaceHeightConstant_one_le _)
  by_cases hf : AbsolutelyIrreducible f
  · obtain ⟨bad, hbad, hcharge⟩ := exists_fin_hypersurface_bad_prime_charge f hf
      (absolute_integer_polynomial_totalDegree_pos f hf) H hH hcoeff
    rw [hypersurfaceBadPrimeFactor_eq_exp f hf rfl bad hbad]
    refine (Real.exp_le_exp.mpr hcharge).trans_eq ?_
    rw [add_assoc, Real.exp_add, Real.exp_log (by positivity)]; ring
  · rw [hypersurfaceBadPrimeFactor_eq_zero f hf]; positivity

end
end CCDN
