module

public import OAI.NumberTheory.DirichletL.Moments.SecondCanonicalLedger

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondMovingSupport

open CanonicalQuadraticSieve CenteredMomentSecondCanonical CenteredMomentSecondCanonicalNonunit CenteredMomentCanonicalFirst CenteredMomentSecondLedger CenteredMomentSupport

local notation "O" => ActualEisensteinCubic.O

variable (C D : Ideal O)

theorem actual_unequal_min_six (hC : Supported C) (hD : Supported D)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D) (w)
    (hne : idealCorrelation C D hC hD (commonFrequencyGenerator C D*w)≠0)
    (P) (hneq : leftExponent C D P≠rightExponent C D P) :
    6∣min (leftExponent C D P) (rightExponent C D P) := by
  let (P : CommonIndex C D) : (Ideal.span {commonPrime C D P}).IsMaximal := by
    rw [commonPrime_span C D hC P];infer_instance
  exact nonzero_unequal_min_six (commonPrime C D P) (commonPrime_supported C D hC P)
    (by rw [commonPrime_span C D hC P];exact common_good C D hC P)
    (by rw [commonPrime_span C D hC P];exact common_odd C D hC P)
    _ _ (leftExponent_pos C D P) (rightExponent_pos C D P) hneq _ (local_nonzero_of_global (commonPrime C D) (commonPrime_supported C D hC)
          (commonPrime_coprime C D hC) (leftExponent C D) (rightExponent C D) w (by
              simpa only [left_generator_product C D hC hCD,right_generator_product C D hC hD hCD,
                commonFrequencyGenerator,idealCorrelation] using hne) P)

variable (U : Finset (CommonIndex C D))

def fixedExponent (P)  :=
  min (leftExponent C D P) (rightExponent C D P)+if P∈nonunitPartitionSet C D U then 1 else 0

def fixedActiveSet  :=
  Finset.univ.filter (fun P=>¬6∣fixedExponent C D U P)
