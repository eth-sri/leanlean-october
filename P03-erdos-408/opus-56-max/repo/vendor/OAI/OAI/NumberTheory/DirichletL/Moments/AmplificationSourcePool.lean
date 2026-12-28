module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationSourceDomain

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentAmplificationSourcePool

open CanonicalQuadraticSieve ConcretePrimeRowBridge CompletedGauss CenteredMomentAmplificationGlobal CenteredMomentAmplificationAllocation CenteredMomentAmplificationSourceDomain CenteredMomentSourceRow CenteredMomentFirstSectors CenteredMomentUnequal

local notation "O" => ActualEisensteinCubic.O

theorem residualIdeal_coprime (p) (hp : Prime p) (I : Ideal O) (hI : Supported I) :
    IsCoprime (Ideal.span {p}) (residualIdeal p hp I) := by
  rw [residualIdeal,dite_eq_left hI,Ideal.isCoprime_span_singleton_iff]
  exact hp.irreducible.coprime_iff_not_dvd.mpr
    (primeRemainder_spec p hp (primaryGenerator I) (supported_primaryGenerator_ne_zero I hI)).2

theorem residualColumns_eq (S) (p : O) (hp : Prime p)
    (hs : Supported (Ideal.span {p})) (hpp : goodLambda^2 ∣ p-1) (k) :
    residualColumns S p hp k=
      (supportedColumns (residualPool (Ideal.span {p} ^k) (pow_ne_zero k hs.1) S)).filter
        (fun I => IsCoprime (Ideal.span {p}) I) := by
  ext I
  constructor
  · intro hI
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hI
    have hsJ := valuationColumns_supported S p k J hJ
    have hh := residualIdeal_reconstruct p hp J hsJ
    rw [(Finset.mem_filter.mp hJ).2] at hh
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨?_,residualIdeal_supported p hp J hsJ⟩,
      residualIdeal_coprime p hp J hsJ⟩
    apply (mem_residualPool _ _ S _).mpr
    rw [hh]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).1
  · intro hI
    obtain ⟨hI,hcop⟩ := Finset.mem_filter.mp hI
    obtain ⟨hpool,hsI⟩ := Finset.mem_filter.mp hI
    let J := Ideal.span {p} ^k*I
    have hsJ : Supported J := by
      rw [supported_mul_iff]
      constructor
      · simpa only [← Ideal.span_singleton_pow] using supported_power p hs k
      · exact hsI
    have hv : multiplicity p (primaryGenerator J)=k := by
      rw [show primaryGenerator J=p^k*primaryGenerator I by
          rw [show J= Ideal.span {p} ^k*I from rfl,primaryGenerator_mul,primaryGenerator_power,
            primaryGenerator_span p hp.ne_zero hpp],multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp
        (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (supported_primaryGenerator_ne_zero I hsI))),
        multiplicity_pow_self_of_prime hp,
        multiplicity_eq_zero_of_not_dvd (hp.irreducible.coprime_iff_not_dvd.mp (by
            apply (Ideal.isCoprime_span_singleton_iff _ _).mp
            rwa [primary_span_supported I hsI])),add_zero]
    refine Finset.mem_image.mpr ⟨J,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_residualPool _ _ S I).mp hpool,hsJ⟩,hv⟩,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero k hs.1)
    have hh := residualIdeal_reconstruct p hp J hsJ
    grind
