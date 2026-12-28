module

public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedGeometry
public import OAI.NumberTheory.DirichletL.Hecke.RowClosure

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialExcludedPeriod

open CanonicalRowCompletion IdealMobiusDivisorSum UniqueFactorizationMonoid HeckeFamily

local notation "O" => ActualEisensteinCubic.O

section
variable (q : ℕ)

def deletedPeriod := 2592*q^2

section
variable (hq : q≠0)
include hq

theorem deletedPeriod_ne_zero:deletedPeriod q≠0 := by
  unfold deletedPeriod
  positivity

theorem excluded_mem_iff(P):
    P∈reflectionExcludedPrimes q ↔ Prime P ∧ P∣Ideal.span {reflectionConductor q} := by
  constructor
  · intro hP
    refine ⟨reflectionExcludedPrimes_prime q P hP,?_⟩
    rcases Finset.mem_union.mp hP with hb|hp
    · rcases Finset.mem_insert.mp hb with rfl|hb
      · apply Ideal.dvd_iff_le.mpr
        apply Ideal.span_singleton_le_span_singleton.mpr
        apply CubicEisenstein.halfPrimary_lambda_dvd_three.trans
        refine ⟨864*q,?_⟩
        unfold reflectionConductor
        push_cast
        ring
      · rw [Finset.mem_singleton.mp hb]
        apply Ideal.dvd_iff_le.mpr
        apply Ideal.span_singleton_le_span_singleton.mpr
        refine ⟨1296*q,?_⟩
        unfold reflectionConductor
        push_cast
        ring
    · exact dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp)
  · rintro ⟨hp,hd⟩
    exact reflectionConductor_prime_mem q hq P hp hd

end

theorem deleted_reflection_ideal:
    Ideal.span {reflectionConductor (deletedPeriod q)}=
      Ideal.span {reflectionConductor q} ^2 := by
  rw [Ideal.span_singleton_pow]
  congr 1
  unfold reflectionConductor deletedPeriod
  push_cast
  ring_nf

theorem deleted_period_ideal:
    Ideal.span {(deletedPeriod q:O)} =
      Ideal.span {(q:O)}*Ideal.span {reflectionConductor q} := by
  rw [Ideal.span_singleton_mul_span_singleton]
  congr 1
  unfold deletedPeriod reflectionConductor
  push_cast
  ring_nf

end

theorem deleted_period_le_modulus (χ:Character)(q:ℕ)(hq:q≠0)
    (hperiod:Ideal.span {(q:O)}≤χ.modulus):
    Ideal.span {(deletedPeriod q:O)}≤
      (χ.excludePrimes (reflectionExcludedPrimes q) (reflectionExcludedPrimes_prime q)).modulus := by
  rw [deleted_period_ideal]
  exact Ideal.mul_mono hperiod (Ideal.dvd_iff_le.mp (by
      apply support_product_dvd (Ideal.span_singleton_eq_bot.not.mpr (reflectionConductor_ne_zero q hq))
      intro P hP
      apply Multiset.mem_toFinset.mpr
      apply (Ideal.mem_normalizedFactors_iff
        (Ideal.span_singleton_eq_bot.not.mpr (reflectionConductor_ne_zero q hq))).mpr
      obtain ⟨hp,hd⟩:= (excluded_mem_iff q hq P).mp hP
      exact ⟨Ideal.isPrime_of_prime hp,Ideal.dvd_iff_le.mp hd⟩))
