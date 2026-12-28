module

public import OAI.NumberTheory.DirichletL.Moments.SecondCanonicalLedger
public import OAI.NumberTheory.DirichletL.Moments.SectorLocalization

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondCanonicalScalar

open CanonicalQuadraticSieve CenteredMomentSecondCanonical CenteredMomentSecondCanonicalFrequency CenteredMomentSecondCanonicalNonunit CenteredMomentCanonicalFirst CenteredMomentPartition CenteredMomentPartitionNorm CenteredMomentSectorLocalization CenteredMomentSupport

local notation "O" => ActualEisensteinCubic.O

variable (C D : Ideal O)

def normalizer (U)  :=
  partitionNormalizer (commonPrime C D) (leftExponent C D) (rightExponent C D) U

theorem normalizer_pos (hC : Supported C) (U) :
    0<normalizer C D U := by
  rw [normalizer,partitionNormalizer_eq_norm_ratio _ (commonPrime_supported C D hC) _ _
    (leftExponent_pos C D) (rightExponent_pos C D)]
  exact div_pos (by
      simp only [commonIdeal, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
      apply Finset.prod_pos
      intro i hi
      apply pow_pos
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ((commonPrime_supported C D hC) i).1))
    (unitIdeal_norm_pos _ (commonPrime_supported C D hC) _)

def retainedScalar (U) (R) (h : O)  :=
  canonicalPartitionScalar C D U (nonunitFrequencyGenerator C D U*h)*
    retainedWeight R (normValue (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U *h))

theorem actual_retained_scalar_norm (hC : Supported C) (hD : Supported D)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
    (U) (R) (h : O) :
    ‖retainedScalar C D U R h*idealCorrelation C D hC hD
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U *h)‖≤1 := by
  have hs := actual_ideal_partition_scalar C D hC hD hCD U (nonunitFrequencyGenerator C D U*h)
  have hw := retainedWeight_bounds R (normValue (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U *h))
  rw [retainedScalar,mul_right_comm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw.1]
  exact (mul_le_of_le_one_left hw.1 (by simpa only [mul_assoc] using hs)).trans hw.2
