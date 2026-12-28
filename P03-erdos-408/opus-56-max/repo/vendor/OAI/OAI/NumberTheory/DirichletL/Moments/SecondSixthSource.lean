module

public import OAI.NumberTheory.DirichletL.Moments.SecondSixthReduction

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSecondSixthSource

open CanonicalQuadraticSieve CanonicalRowCompletion CenteredMomentSecondCanonical CenteredMomentSecondCanonicalNonunit CenteredMomentSecondMovingSupport CenteredMomentSecondSixthReduction CenteredMomentCanonicalFirst

local notation "O" => ActualEisensteinCubic.O

theorem fixed_sixth_coefficient (C D) (U)
    (I : Ideal O) (hI : Supported I) :
    idealRowHom (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) I=
      idealRowHom (reducedNumerator C D U) I*
        if IsCoprime I (Ideal.span {sixthFactor C D U}) then 1 else 0 := by
  rw [fixed_sixth_factorization,idealRowHom_argument_mul,idealRowHom_sixth_mask _ I hI]

abbrev ActiveIndex (C D) (U) := ↥(fixedActiveSet C D U)

variable (C D : Ideal O) (U : Finset (CommonIndex C D))

section
variable (P : ActiveIndex C D U)

def activePrime  := commonPrime C D P.val

def activeExponent  := fixedExponent C D U P.val%6

end

theorem reducedNumerator_active_product :
    reducedNumerator C D U=∏ P : ActiveIndex C D U,activePrime C D U P^activeExponent C D U P := by
  simp only [activePrime,activeExponent]
  rw [Finset.prod_coe_sort (fixedActiveSet C D U)
    (fun P : CommonIndex C D=>commonPrime C D P^(fixedExponent C D U P%6))]
  unfold reducedNumerator
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro P hP hn
  simp only [Nat.mod_eq_zero_of_dvd (by simpa only [fixedActiveSet,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hn),pow_zero]
