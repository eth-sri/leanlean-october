/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IdealZeroLocus
public import CCDN.Height.Box
public import CCDN.Hilbert.AffineCurveDegree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.HopkinsLevitzki

/-! Finite minimal-prime components and their zero-set cover. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def minimalPrimeComponents {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : Finset (Ideal R) :=
  (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).toFinset

@[simp] lemma mem_minimalPrimeComponents {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I P : Ideal R} : P ∈ minimalPrimeComponents I ↔ I.IsMinimalPrime P :=
  Set.Finite.mem_toFinset _

lemma minimalPrimeComponents_isPrime {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I P : Ideal R} (hP : P ∈ minimalPrimeComponents I) : P.IsPrime :=
  (mem_minimalPrimeComponents.mp hP).isPrime

lemma le_minimalPrimeComponents {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I P : Ideal R} (hP : P ∈ minimalPrimeComponents I) : I ≤ P :=
  (mem_minimalPrimeComponents.mp hP).le

lemma minimalPrimeComponents_eq_of_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I P Q : Ideal R} (hP : P ∈ minimalPrimeComponents I)
    (hQ : Q ∈ minimalPrimeComponents I) (hPQ : P ≤ Q) : P = Q :=
  (mem_minimalPrimeComponents.mp hQ).eq_of_le (mem_minimalPrimeComponents.mp hP).prop hPQ

theorem idealZeroLocus_eq_union_minimalPrimeComponents {n : ℕ}
    (I : Ideal (CoordinatePolynomial n)) :
    idealZeroLocus I = ⋃ P ∈ minimalPrimeComponents I, idealZeroLocus P := by
  ext x; constructor
  · intro hx
    have : (RingHom.ker (eval x)).IsPrime := RingHom.ker_isPrime (eval x)
    obtain ⟨P, hP, hPJ⟩ := Ideal.exists_minimalPrimes_le (show I ≤ RingHom.ker (eval x) from hx)
    exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨mem_minimalPrimeComponents.mpr hP, fun _ hf => hPJ hf⟩⟩
  · intro hx; obtain ⟨P, hxP⟩ := Set.mem_iUnion.mp hx; obtain ⟨hP, hxP⟩ := Set.mem_iUnion.mp hxP
    exact fun _ hf => hxP _ (le_minimalPrimeComponents hP hf)

theorem exists_prime_component_separators {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (P : ι → Ideal R)
    (hprime : ∀ i, (P i).IsPrime) (hanti : ∀ i j, P i ≤ P j → i = j) :
    ∃ a : ι → R, (∀ i, a i ∉ P i) ∧ ∀ i j, i ≠ j → a i ∈ P j := by
  classical
  have hex (i : ι) : ∃ a : R, a ∉ P i ∧ ∀ j, i ≠ j → a ∈ P j := by
    have hw (j : {j : ι // j ≠ i}) : ∃ x : R, x ∈ P j.1 ∧ x ∉ P i := by
      by_contra! h; exact j.2 (hanti j.1 i h)
    choose w hwmem hwnot using hw
    have : (P i).IsPrime := hprime i
    exact ⟨∏ j, w j, by rw [Ideal.IsPrime.prod_mem_iff]; rintro ⟨j, _, hj⟩; exact hwnot j hj,
      fun j hij => (P j).prod_mem (Finset.mem_univ (⟨j, hij.symm⟩ : {j : ι // j ≠ i})) (hwmem ⟨j, hij.symm⟩)⟩
  choose a ha hsep using hex; exact ⟨a, ha, hsep⟩

def polynomialSectionIdeal {K σ : Type*} [Field K] (f g : MvPolynomial σ K) :
    Ideal (MvPolynomial σ K) := Ideal.span {f, g}

lemma polynomialSectionIdeal_first_mem {K σ : Type*} [Field K] (f g : MvPolynomial σ K) :
    f ∈ polynomialSectionIdeal f g := Ideal.subset_span (by simp)

lemma polynomialSectionIdeal_second_mem {K σ : Type*} [Field K] (f g : MvPolynomial σ K) :
    g ∈ polynomialSectionIdeal f g := Ideal.subset_span (by simp)

lemma idealZeroLocus_polynomialSectionIdeal {n : ℕ} (f g : CoordinatePolynomial n) :
    idealZeroLocus (polynomialSectionIdeal f g) = zeroLocus f ∩ zeroLocus g := by
  ext x; constructor
  · intro hx; exact ⟨hx f (polynomialSectionIdeal_first_mem f g), hx g (polynomialSectionIdeal_second_mem f g)⟩
  · rintro ⟨hxf, hxg⟩
    have hI : polynomialSectionIdeal f g ≤ RingHom.ker (eval x) := Ideal.span_le.mpr fun p hp => by
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · exact hxf
      · rw [Set.mem_singleton_iff.mp hp]; exact hxg
    exact fun _ hp => hI hp

end
end CCDN
