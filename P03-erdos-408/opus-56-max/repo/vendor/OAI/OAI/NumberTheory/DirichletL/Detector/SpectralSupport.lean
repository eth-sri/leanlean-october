module

public import OAI.NumberTheory.DirichletL.Detector.PhysicalMellinCoefficient
public import OAI.NumberTheory.DirichletL.Detector.RadialSpectral

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CompletedGauss CanonicalQuadraticSieve ProbeCompleted ProbeRow

local notation "O" => ActualEisensteinCubic.O

variable (S : Finset (Ideal O)) (hbad : fixedBadPrimes⊆S)
include hbad

lemma supported_of_source_exclusions (I) (hI : I≠0)
    (hS : ∀P∈S,¬P∣I) : Supported I := by
  refine ⟨hI,?_⟩
  intro P hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  let : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  apply (prime_good_iff_not_bad P).mpr
  intro hb
  exact hS P (hbad hb) (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)

lemma spectralSummand_support
    (D I J) (Ψ) (t)
    (h : spectralSummand S D Ψ t I J≠0) :
    Squarefree I ∧ Supported I ∧ Supported J := by
  have hm := spectralSummand_mask_nonzero S D I J Ψ t h
  have hex : ∀P∈S,¬P∣I*J^3 := by
    unfold completedMask at hm
    grind
  refine ⟨by
      by_contra hn
      exact h (by simp [spectralSummand,columnWeight,squarefreeGaussCoefficient,hn]),supported_of_source_exclusions S hbad I (by
      intro hz
      subst I
      exact h (by simp [spectralSummand])) ?_,
    supported_of_source_exclusions S hbad J (by
        intro hz
        subst J
        exact h (by simp [spectralSummand])) ?_⟩
  · intro P hP hd
    exact hex P hP (dvd_mul_of_dvd_left hd _)
  · intro P hP hd
    exact hex P hP (dvd_mul_of_dvd_right (hd.trans (dvd_pow_self J (by decide))) _)
