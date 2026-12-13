module

public import OAI.NumberTheory.PrimeGaps.MangoldtBounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

namespace OAI

namespace LargePrimeGaps

open scoped Classical

noncomputable def primeCharacterPrefix (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ - if χ = 1 then (x : ℂ) else 0

theorem vonMangoldt_noncoprime_sum_le (X : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ n ∈ (Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n) ≤ (Nat.log 2 X : ℝ) * Real.log q := by
  classical
  let S := (Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have he : (∑ n ∈ (Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n) = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    simp only [S, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hcop : Nat.Coprime n q <;> by_cases hn : ArithmeticFunction.vonMangoldt n = 0 <;> simp [hcop, hn]
  rw [he]
  have hsub : S ⊆ (q ^ (Nat.log 2 X)).divisors := by
    intro n hn
    obtain ⟨hnI, hnq, hnv⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, k, hp, _hk, hpkn⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hdp : p ∣ q := by
      by_contra hd
      have hc := (hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k ≤ Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
      calc
        2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp'.two_le k
        _ = n := hpkn
        _ ≤ X := (Finset.mem_Ioc.mp hnI).2
    apply Nat.mem_divisors.mpr
    refine ⟨?_, pow_ne_zero _ (ne_of_gt hq)⟩
    rw [← hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _ ≤ ∑ n ∈ (q ^ (Nat.log 2 X)).divisors, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q ^ (Nat.log 2 X) : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = _ := by rw [Nat.cast_pow, Real.log_pow]

theorem primitiveCharacter_eq_one_iff {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  have : NeZero q := ⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h, DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

theorem primeCharacterPrefix_primitive_difference (x : ℝ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterPrefix x χ - primeCharacterPrefix x χ.primitiveCharacter‖ ≤
      (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log q := by
  have hsame (n : ℕ) (hn : Nat.Coprime n q) :
      χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod q) := by
    simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hzero (n : ℕ) (hn : ¬Nat.Coprime n q) : χ (n : ZMod q) = 0 :=
    χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
  calc
    _ = ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)) *
        (ArithmeticFunction.vonMangoldt n : ℂ)‖ := by
      congr 1
      simp only [primeCharacterPrefix, sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ‖(χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor)) *
        (ArithmeticFunction.vonMangoldt n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q), ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : Nat.Coprime n q
      · simp [hn, hsame n hn]
      · simp only [ite_eq_left hn, hzero n hn, zero_sub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
          (χ.primitiveCharacter.norm_le_one _)
    _ ≤ _ := vonMangoldt_noncoprime_sum_le _ hq

theorem primeCharacterError_primitive_difference (x : ℝ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ - primeCharacterError x χ.primitiveCharacter‖ ≤
      (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log q := by
  have he : primeCharacterError x χ - primeCharacterError x χ.primitiveCharacter =
      primeCharacterPrefix x χ - primeCharacterPrefix x χ.primitiveCharacter := by
    simp only [primeCharacterError, primitiveCharacter_eq_one_iff hq χ]
    ring
  rw [he]
  exact primeCharacterPrefix_primitive_difference x hq χ

theorem primeCharacterError_le_primitive (x : ℝ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError x χ‖ ≤ ‖primeCharacterError x χ.primitiveCharacter‖ +
      (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log q := by
  have hn := norm_add_le (primeCharacterError x χ.primitiveCharacter)
    (primeCharacterError x χ - primeCharacterError x χ.primitiveCharacter)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add_right (primeCharacterError_primitive_difference x hq χ) _)

end LargePrimeGaps

end OAI
