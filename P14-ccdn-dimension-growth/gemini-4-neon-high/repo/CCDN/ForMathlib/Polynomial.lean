/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Finite differences, derivatives and resultants of univariate polynomials. -/

@[expose] public section

namespace Polynomial

section FiniteDifference

variable {K : Type*} [Field K] [CharZero K]

private theorem natDegree_and_leadingCoeff_comp_X_add_C_sub_self
    (P : K[X]) {m : ℕ} (hm : P.natDegree = m + 1) (s : K) (hs : s ≠ 0) :
    (P.comp (X + C s) - P).natDegree = m ∧
      (P.comp (X + C s) - P).leadingCoeff = P.leadingCoeff * (m + 1) * s := by
  have hP : P ≠ 0 := fun h => by simp [h] at hm
  have hform := eq_X_add_C_of_natDegree_le_one (show (hasseDeriv m P).natDegree ≤ 1 by
    have := natDegree_hasseDeriv_le P m; omega)
  have hcoeff : (P.comp (X + C s) - P).coeff m = P.leadingCoeff * (m + 1) * s := by
    rw [coeff_sub, ← taylor_apply, taylor_coeff, hform]
    simp only [eval_add, eval_mul, eval_C, eval_X, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
    rw [show 1 + m = m + 1 by omega, Nat.choose_succ_self_right, ← hm, coeff_natDegree, hm, Nat.cast_add, Nat.cast_one]
    ring
  have hcoeff0 : (P.comp (X + C s) - P).coeff m ≠ 0 :=
    hcoeff ▸ mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (Nat.cast_add_one_ne_zero m)) hs
  have hdeg : (P.comp (X + C s) - P).natDegree = m := le_antisymm (by
    have hlt := degree_sub_lt_right (degree_taylor P s) hP (leadingCoeff_taylor s P)
    change (P.comp (X + C s) - P).degree < P.degree at hlt
    rw [degree_eq_natDegree (fun h => by simp [h] at hcoeff0), degree_eq_natDegree hP, Nat.cast_lt] at hlt
    omega) (le_natDegree_of_ne_zero hcoeff0)
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hcoeff]⟩

theorem natDegree_comp_X_add_C_sub_self (P : K[X]) {m : ℕ} (hm : P.natDegree = m + 1)
    (s : K) (hs : s ≠ 0) : (P.comp (X + C s) - P).natDegree = m :=
  (natDegree_and_leadingCoeff_comp_X_add_C_sub_self P hm s hs).1

theorem leadingCoeff_comp_X_add_C_sub_self (P : K[X]) {m : ℕ} (hm : P.natDegree = m + 1)
    (s : K) (hs : s ≠ 0) :
    (P.comp (X + C s) - P).leadingCoeff = P.leadingCoeff * (m + 1) * s :=
  (natDegree_and_leadingCoeff_comp_X_add_C_sub_self P hm s hs).2

end FiniteDifference

theorem derivative_ne_zero_of_natCast_natDegree_ne_zero {R : Type*} [Semiring R]
    [NoZeroDivisors R] {f : R[X]} (hn : (f.natDegree : R) ≠ 0) : derivative f ≠ 0 := fun hz => by
  have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hc := congrArg (fun g : R[X] => g.coeff (f.natDegree - 1)) hz
  rw [coeff_derivative, show f.natDegree - 1 + 1 = f.natDegree by omega, coeff_zero,
    show ((f.natDegree - 1 : ℕ) : R) + 1 = (f.natDegree : R) by rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos]] at hc
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr fun h => by simp [h] at hpos) hn hc

theorem exists_divided_difference {R : Type*} [CommRing R] (f : R[X]) (y z : R) :
    ∃ q : R, f.eval y - f.eval z = (y - z) * q ∧ y - z ∣ q - f.derivative.eval z := by
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr (show (f - C (f.eval z)).IsRoot z by simp [IsRoot])
  have he := congrArg (Polynomial.eval y) hg
  simp only [eval_sub, eval_C, eval_mul, eval_X] at he
  have hder := congrArg (fun p : R[X] => p.derivative.eval z) hg
  simp only [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_X, eval_add,
    eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, one_mul, add_zero] at hder
  exact ⟨g.eval y, he, hder ▸ Polynomial.sub_dvd_eval_sub y z g⟩

end Polynomial

namespace Matrix
open Polynomial

theorem natDegree_det_le {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R[X]) (D : ℕ) (hM : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ =>
    (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (Finset.sum_le_sum fun i _ => hM (σ i) i).trans_eq (by simp)

end Matrix

namespace Polynomial

theorem natDegree_resultant_le {R : Type*} [CommRing R] (f g : R[X][X]) (m n D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (f.resultant g m n).natDegree ≤ (m + n) * D := by
  simpa only [Fintype.card_fin, resultant] using Matrix.natDegree_det_le (f.sylvester g m n) D fun i j => by
    induction j using Fin.addCases with
    | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs; exact hg _; simp
    | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs; exact hf _; simp

theorem resultant_ne_zero_of_irreducible_of_natDegree_lt {K : Type*} [Field K] (f g : K[X])
    (hf : Irreducible f) (hg : g ≠ 0) (hdeg : g.natDegree < f.natDegree) (n : ℕ) (hn : g.natDegree ≤ n) :
    f.resultant g f.natDegree n ≠ 0 := by
  rw [show n = g.natDegree + (n - g.natDegree) by omega, resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree]
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf.ne_zero))
    (resultant_ne_zero f g (hf.coprime_iff_not_dvd.mpr fun h => not_le_of_gt hdeg (natDegree_le_of_dvd h hg)))

end Polynomial
