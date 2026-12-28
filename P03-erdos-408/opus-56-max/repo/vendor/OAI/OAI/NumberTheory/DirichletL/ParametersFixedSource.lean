module

public import OAI.NumberTheory.DirichletL.ParametersHighData
public import OAI.NumberTheory.DirichletL.ParametersProbeWindows
public import OAI.NumberTheory.DirichletL.PrimeRows.FirstTail

public section

namespace OAI.SevenEighths.Parameters

open ProbePhysical ProbeHighRowFamily CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

lemma fixed_bad_primes_prime : ∀ P∈fixedBadPrimes,Prime P := by
  intro P hP
  rcases Finset.mem_insert.mp hP with hP|hP
  · subst P
    exact Ideal.prime_of_isPrime
      (Ideal.span_singleton_eq_bot.not.mpr PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero)
      lambdaIdeal_maximal.isPrime
  · have he := Finset.mem_singleton.mp hP
    subst P
    exact Ideal.prime_of_isPrime
      (Ideal.span_singleton_eq_bot.not.mpr (by norm_num))
      twoIdeal_maximal.isPrime

theorem exists_fixed_source (e) (he : 0<e)
    (S₀) (hS₀ : ∀P∈S₀,Prime P) :
    ∃ S, S₀⊆S ∧ SourceExclusions S ∧
      FirstTail (4*e) S ∧ ∀P∈S,P.IsMaximal := by
  obtain ⟨S,hsub,hS,hfirst⟩ := exists_both_source_exclusions (4*e) (by positivity)
    (S₀∪fixedBadPrimes)
    (fun P hP => (Finset.mem_union.mp hP).elim (hS₀ P) (fixed_bad_primes_prime P))
    Finset.subset_union_right
  refine ⟨S,Finset.subset_union_left.trans hsub,hS,hfirst,?_⟩
  intro P hP
  exact (Ideal.isPrime_of_prime (hS.prime P hP)).isMaximal (hS.prime P hP).ne_zero
