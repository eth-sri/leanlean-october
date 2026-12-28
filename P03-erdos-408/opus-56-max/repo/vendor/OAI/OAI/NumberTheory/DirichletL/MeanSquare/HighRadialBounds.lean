module

public import OAI.NumberTheory.DirichletL.MeanSquare.DiagonalDensity

public section

namespace OAI.InitialMeanSquare

open Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding NumberField Set

open scoped Classical

section

open ConcretePrimeRowBridge

theorem outside_factors_mem_pool (S : Finset (Ideal O)) (D)
    {I : Ideal O} (hI : I ∈ outsideIdealsUpTo S D) :
    ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I,
      Q ∈ primePool (outsideSquarefreeIdeals S D) := by
  intro Q hQ
  obtain ⟨hprime,hdiv⟩ :=
    (UniqueFactorizationMonoid.mem_normalizedFactors_iff
      (outsideIdealsUpTo_ne_bot S D I hI)).mp hQ
  apply mem_primePool_iff.mpr
  refine ⟨Q, Finset.mem_filter.mpr ⟨mem_outsideIdealsUpTo.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr
              (fun hz => hprime.ne_zero (Ideal.absNorm_eq_zero_iff.mp hz)), (Nat.le_of_dvd (mem_outsideIdealsUpTo.mp hI).1 (map_dvd Ideal.absNorm hdiv)).trans (mem_outsideIdealsUpTo.mp hI).2.1,
          fun P hP hPQ => (mem_outsideIdealsUpTo.mp hI).2.2 P hP (hPQ.trans hdiv)⟩,hprime.squarefree⟩,?_⟩
  exact (UniqueFactorizationMonoid.mem_normalizedFactors_iff hprime.ne_zero).mpr
    ⟨hprime,dvd_rfl⟩
