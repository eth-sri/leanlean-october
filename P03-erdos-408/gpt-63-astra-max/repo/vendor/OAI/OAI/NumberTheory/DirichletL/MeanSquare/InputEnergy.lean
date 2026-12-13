module

public import OAI.NumberTheory.DirichletL.Eisenstein.DirichletForm

@[expose] public noncomputable section

namespace OAI.InitialMeanSquare
open scoped Topology Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open ConcretePrimeRowBridge CanonicalQuadraticSieve
open FirstPassCubeLabels (primeProductNorm columnLog)

variable (F : Finset <| Ideal O) (hF : ∀ I ∈ F, Admissible I) (S : Finset <| primePool F)
include hF

theorem poolProduct_admissible : Admissible <| ∏ i ∈ S,i.val := by
  have hp (i : primePool F) :=
    Ideal.prime_of_isPrime (NeZero.ne i.val) inferInstance
  have hn : (∏ i ∈ S,i.val) ≠ (0 : Ideal O) :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hp i |>.ne_zero
  refine ⟨hn, ?_, ?_⟩
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      exact Ideal.isCoprime_of_isMaximal (fun he => hij <| Subtype.ext he) |>.isRelPrime
    · intro i hi
      exact hp i |>.squarefree
  · intro P hP
    obtain ⟨hprime, hdiv⟩ := UniqueFactorizationMonoid.mem_normalizedFactors_iff hn |>.mp hP
    obtain ⟨i, hi, hPi⟩ := hprime.dvd_finsetProd_iff (fun i : primePool F => i.val) |>.mp hdiv
    rw [prime_dvd_prime_iff_eq hprime (hp i) |>.mp hPi]
    exact ⟨poolGood F hF i, poolOdd F hF i⟩

theorem poolPrimary_norm :
    primeProductNorm (poolPrimary F) S = 𝒩 (∏ i ∈ S,i.val) := by
  rw [primeProductNorm, eisEmbedding_norm_sq_eq_absNorm_span, FiniteGaussPhase.span_finset_prod]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  exact poolPrimary_span F hF i

end OAI.InitialMeanSquare
