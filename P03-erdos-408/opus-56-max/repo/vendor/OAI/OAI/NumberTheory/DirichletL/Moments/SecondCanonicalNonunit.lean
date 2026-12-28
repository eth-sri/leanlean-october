module

public import OAI.NumberTheory.DirichletL.Moments.SecondCanonicalFrequency

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSecondCanonicalNonunit

open CanonicalQuadraticSieve CenteredMomentSecondCanonical CenteredMomentSecondCanonicalFrequency CenteredMomentCanonicalFirst CenteredMomentSecondLedger

local notation "O" => ActualEisensteinCubic.O

variable (C D : Ideal O)

def equalActiveSet  :=
  Finset.univ.filter (fun P=>leftExponent C D P=rightExponent C D P ∧ ¬6∣leftExponent C D P)

section
variable (U : Finset (CommonIndex C D))

def nonunitPartitionSet  :=
  equalActiveSet C D\U

def nonunitFrequencyGenerator  :=
  ∏ P∈nonunitPartitionSet C D U,commonPrime C D P

theorem nonunitPartitionSet_eq_actual
    (w) (hpart : canonicalPartition C D U w) :
    nonunitPartitionSet C D U=actualNonunitSet (commonPrime C D) (leftExponent C D) (rightExponent C D) w := by
  rw [nonunitPartitionSet,←hpart]
  ext P
  simp only [equalActiveSet,actualUnitSet,actualNonunitSet,Finset.mem_sdiff,Finset.mem_filter,
    Finset.mem_univ,true_and]
  tauto

end

theorem nonunitFrequencyGenerator_ne_zero (hC : Supported C)
    (U) : nonunitFrequencyGenerator C D U≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun P _=>
    CenteredMomentSupportedCorrelation.supported_element_ne_zero _ (commonPrime_supported C D hC P))
