module

public import OAI.NumberTheory.DirichletL.Moments.SecondCanonicalNonunit
public import OAI.NumberTheory.DirichletL.Moments.RankinLabels

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentSecondCanonicalLedger

open CanonicalQuadraticSieve CenteredMomentSecondCanonical CenteredMomentSecondCanonicalNonunit CenteredMomentCanonicalFirst CenteredMomentPartition CenteredMomentPartitionNorm

local notation "O" => ActualEisensteinCubic.O

theorem span_finset_product {ι } (S) (p : ι→O) :
    Ideal.span {∏ i∈S,p i}=∏ i∈S,Ideal.span {p i} := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,
      ←Ideal.span_singleton_mul_span_singleton,ih]

variable (C D : Ideal O)

theorem commonFrequencyGenerator_span (_hC : Supported C) :
    Ideal.span {commonFrequencyGenerator C D}=
      commonIdeal (commonPrime C D) (leftExponent C D) (rightExponent C D) := by
  simp only [commonFrequencyGenerator,span_finset_product,←Ideal.span_singleton_pow,commonIdeal]

theorem nonunitFrequencyGenerator_span
    (U) :
    Ideal.span {nonunitFrequencyGenerator C D U}=
      unitIdeal (commonPrime C D) (nonunitPartitionSet C D U) := by
  simp only [nonunitFrequencyGenerator,span_finset_product,unitIdeal]

theorem actual_partitionNormalizer (hC : Supported C)
    (U) :
    partitionNormalizer (commonPrime C D) (leftExponent C D) (rightExponent C D) U=
      Ideal.absNorm (Ideal.span {commonFrequencyGenerator C D}) /
        Ideal.absNorm (∏ P∈U,P.val) := by
  rw [partitionNormalizer_eq_norm_ratio _ (commonPrime_supported C D hC) _ _
    (leftExponent_pos C D) (rightExponent_pos C D),←commonFrequencyGenerator_span C D hC]
  simp only [unitIdeal,commonPrime_span C D hC]
