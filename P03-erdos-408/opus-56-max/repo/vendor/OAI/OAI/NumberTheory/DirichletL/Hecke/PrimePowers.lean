module

public import OAI.NumberTheory.DirichletL.Hecke.PrimeDyadic
public import OAI.NumberTheory.DirichletL.PrimeCounting.IdealPrimeMass

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckePrimePowers

open HeckeFamily

theorem nonprime_primePow_powerful {I : Ideal O} (hpow : IsPrimePow I) (hprime : ¬Prime I) :
    CompletedGauss.PowerfulIdeal I := by
  obtain ⟨P,k,hP,hk,rfl⟩ := hpow
  refine ⟨pow_ne_zero _ hP.ne_zero,?_⟩
  intro Q hQ
  rw [hP.irreducible.normalizedFactors_pow] at hQ ⊢
  have hQP := (Multiset.mem_replicate.mp hQ).2
  subst Q
  simpa using by
      by_contra h
      have hk1 : k=1 := by omega
      subst k
      grind

section
variable (I : Ideal O)

def logWeight  := IdealMangoldt.value I / Real.log (Ideal.absNorm I)

theorem logWeight_nonneg : 0≤logWeight I :=
  div_nonneg (IdealMangoldt.value_nonneg _) (Real.log_natCast_nonneg _)

end

theorem sum_prime_extraction (χ) (S) (f : Ideal O→ℂ) :
    ∑ I∈S, (logWeight I : ℂ)*idealCoeff χ I*f I -
      ∑ I∈S.filter Prime, idealCoeff χ I*f I =
      ∑ I∈S.filter (fun I => IsPrimePow I ∧ ¬Prime I),
        (logWeight I : ℂ)*idealCoeff χ I*f I := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases hP : Prime I
  · simp only [hP, ite_true, not_true_eq_false, and_false, ite_false,
      show logWeight I=1 by
          have hp2 : (2 : ℝ)≤I.absNorm := by
            exact_mod_cast SmoothMobiusCorrection.prime_norm_two_le ⟨I,hP⟩
          rw [logWeight, PNT.IdealPrimeMass.value_prime hP, div_self (Real.log_pos (by linarith)).ne'], Complex.ofReal_one, one_mul, sub_self]
  · by_cases hp : IsPrimePow I
    · grind
    · simp [hP,hp, show logWeight I=0 by simp only [logWeight, IdealMangoldt.value, ite_eq_right hp, zero_div]]
