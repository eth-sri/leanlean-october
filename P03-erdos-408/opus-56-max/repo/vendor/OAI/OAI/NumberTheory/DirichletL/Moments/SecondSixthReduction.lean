module

public import OAI.NumberTheory.DirichletL.Moments.SecondMovingSupport
public import OAI.NumberTheory.DirichletL.Moments.FixedRowMask

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondSixthReduction

open HeckeFamily HeckeRowClosure CanonicalRowCompletion CanonicalQuadraticSieve CenteredMomentSecondCanonical CenteredMomentSecondCanonicalNonunit CenteredMomentCanonicalFirst CenteredMomentSecondMovingSupport CenteredMomentSupportedCorrelation

local notation "O" => ActualEisensteinCubic.O

section
variable (C D : Ideal O)

section
variable (U : Finset (CommonIndex C D))

def reducedNumerator  :=
  ∏ P : CommonIndex C D,commonPrime C D P^(fixedExponent C D U P%6)

def sixthFactor  :=
  ∏ P : CommonIndex C D,commonPrime C D P^(fixedExponent C D U P/6)

theorem fixed_numerator_product :
    commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U=
      ∏ P : CommonIndex C D,commonPrime C D P^fixedExponent C D U P := by
  rw [commonFrequencyGenerator,show nonunitFrequencyGenerator C D U= ∏ P : CommonIndex C D,if P∈nonunitPartitionSet C D U then commonPrime C D P else 1 by simp only [nonunitFrequencyGenerator,Finset.prod_ite_mem,Finset.univ_inter],←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro P hP
  simp only [fixedExponent,pow_add]
  simp

theorem fixed_sixth_factorization :
    commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U=
      reducedNumerator C D U* sixthFactor C D U ^6 := by
  rw [fixed_numerator_product,reducedNumerator,sixthFactor,←Finset.prod_pow,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro P hP
  rw [←pow_mul,←pow_add]
  congr 1
  omega

end

theorem reducedNumerator_ne_zero (hC : Supported C) (U) :
    reducedNumerator C D U≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun P _=>pow_ne_zero _
    (supported_element_ne_zero _ (commonPrime_supported C D hC P)))

end

theorem fixed_sixth_row (η) (m h n) (C D)
    (U) :
    rowTwist (elementHom η) m 1
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U *h) n=
    rowTwist (elementHom η) (m*sixthFactor C D U) 1 (reducedNumerator C D U*h) n := by
  rw [fixed_sixth_factorization]
  exact congrArg
    (fun x => elementHom η n * idealRowHom x (Ideal.span {n})) (by ring)
