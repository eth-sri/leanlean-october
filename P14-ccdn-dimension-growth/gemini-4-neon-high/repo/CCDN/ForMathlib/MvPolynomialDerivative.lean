/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Partial derivatives: the chain rule and vanishing derivatives. -/

@[expose] public section

namespace CharP

theorem natCast_ne_zero_of_lt (R : Type*) [AddMonoidWithOne R] {p : ℕ} [CharP R p] {n : ℕ}
    (hn : n ≠ 0) (hnp : n < p) : (n : R) ≠ 0 := fun h =>
  Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) hnp ((cast_eq_zero_iff R p n).mp h)

end CharP

namespace MvPolynomial

theorem pderiv_algHom {K σ τ : Type*} [CommRing K] [Fintype σ]
    (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) (f : MvPolynomial σ K) (k : τ) :
    pderiv k (φ f) = ∑ i, φ (pderiv i f) * pderiv k (φ (X i)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ hf hg => simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f j hf =>
    rw [map_mul, pderiv_mul, hf]
    calc _ = ∑ i, (φ (pderiv i f) * φ (X j) * pderiv k (φ (X i)) +
              if j = i then φ f * pderiv k (φ (X i)) else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := Finset.sum_congr rfl fun i _ => by by_cases hi : j = i <;> simp [pderiv_X, hi, add_mul, mul_comm, add_comm]

variable {R σ : Type*}

theorem coeff_mul_natCast_eq_zero_of_pderiv_eq_zero [CommSemiring R] {f : MvPolynomial σ R}
    {i : σ} (h : pderiv i f = 0) (m : σ →₀ ℕ) : f.coeff m * (m i : R) = 0 := by
  classical
  rcases Nat.eq_zero_or_pos (m i) with hmi | hmi
  · simp [hmi]
  have hu : m - Finsupp.single i 1 + Finsupp.single i 1 = m := tsub_add_cancel_of_le fun j => by
    rcases eq_or_ne j i with rfl | hji
    · simpa using Nat.one_le_iff_ne_zero.mpr hmi.ne'
    · simp [Finsupp.single_eq_of_ne hji]
  have hc : (pderiv i f).coeff (m - Finsupp.single i 1) = 0 := by simp [h]
  rwa [coeff_pderiv, hu, Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel hmi] at hc

theorem notMem_vars_of_pderiv_eq_zero [CommSemiring R] [NoZeroDivisors R]
    {f : MvPolynomial σ R} {i : σ} (h : pderiv i f = 0)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ f.degreeOf i → (n : R) ≠ 0) : i ∉ f.vars := by
  classical
  intro hi; obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  exact mul_ne_zero (mem_support_iff.mp hm)
    (hchar _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)) (monomial_le_degreeOf i hm))
    (coeff_mul_natCast_eq_zero_of_pderiv_eq_zero h m)

theorem exists_pderiv_ne_zero [CommSemiring R] [NoZeroDivisors R] {f : MvPolynomial σ R}
    (hpos : 0 < f.totalDegree)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ f.totalDegree → (n : R) ≠ 0) :
    ∃ i, pderiv i f ≠ 0 := by
  classical
  obtain ⟨m, hm, i, hi⟩ : ∃ m ∈ f.support, ∃ i, m i ≠ 0 :=
    by_contra fun h => by push Not at h; exact hpos.ne' ((totalDegree_eq_zero_iff (p := f)).mpr h)
  exact ⟨i, fun hz => notMem_vars_of_pderiv_eq_zero hz
    (fun n hn hle => hchar n hn (hle.trans (degreeOf_le_totalDegree f i)))
    ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩)⟩

end MvPolynomial
