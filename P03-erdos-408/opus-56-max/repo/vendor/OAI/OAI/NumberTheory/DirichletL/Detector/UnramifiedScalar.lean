module

public import OAI.NumberTheory.DirichletL.Detector.ScalarTable
public import OAI.NumberTheory.DirichletL.Detector.PrimeConstants

public section

namespace OAI.SevenEighths.ProbePrimePower

open CompletedGauss ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (hp : Prime p) [(Ideal.span {p} : Ideal O).IsMaximal]
  (hg : goodLambda ∉ Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2)

include hc

variable (r m : ℕ)

theorem unramified_even_kzero :
    positiveScalar p hp.ne_zero (actualSextic (Ideal.span {p}) hg) (6*r+5) 0 (6*m) =
      if r+1 ≤ m then
        Ideal.absNorm (Ideal.span {p}) ^(6*r+5) * ((Ideal.absNorm (Ideal.span {p}):ℂ)-1)
      else 0 := by
  rw [positiveScalar_kzero, actualSextic_primePowerGauss_at_pow p hp hg hc,
    ite_eq_left (by omega)]
  by_cases hm : r+1 ≤ m
  · rw [ite_eq_left hm, ite_eq_left (by omega), ite_eq_left (by omega), pow_succ]
    ring
  grind

theorem unramified_squarefree_kzero :
    positiveScalar p hp.ne_zero (actualSextic (Ideal.span {p}) hg) (6*r) 0 (6*m) =
      if m=r then Ideal.absNorm (Ideal.span {p}) ^(6*r) *
        primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg) 1 else 0 := by
  rw [positiveScalar_kzero, actualSextic_primePowerGauss_at_pow p hp hg hc,
    ite_eq_right (by omega), actualSextic_pow_six_mul_add _ hg hc, pow_one]
  simp

theorem unramified_squarefree_kone :
    positiveScalar p hp.ne_zero (actualSextic (Ideal.span {p}) hg) (6*r) 1 (6*m) =
      if r<m then
        (actualSextic (Ideal.span {p}) hg (-1))⁻¹ *
          primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg) 1 *
          (Ideal.absNorm (Ideal.span {p}) ^(6*r) * (Ideal.absNorm (Ideal.span {p}) -1))
      else 0 := by
  rw [positiveScalar_actual_table p hp hg hc, ite_eq_right (by decide)]
  by_cases hm : r<m
  · rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left hm, gaussValuationTable,
      ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), pow_succ]
    ring
  · rw [ite_eq_right hm]
    by_cases hm0 : m=0
    · grind
    · rw [ite_eq_left ⟨rfl, by omega⟩, gaussValuationTable,
        ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero]

theorem unramified_even_kone :
    positiveScalar p hp.ne_zero (actualSextic (Ideal.span {p}) hg) (6*r+5) 1 (6*m) =
      if m=r+1 then (Ideal.absNorm (Ideal.span {p}):ℂ)^(6*r+6) else 0 := by
  rw [positiveScalar_actual_table p hp hg hc, ite_eq_right (by decide)]
  by_cases hm : m=r+1
  · subst m
    rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left rfl, gaussValuationTable,
      ite_eq_right (by omega), ite_eq_left (by omega),
      actualSextic_pow_six_mul_add _ hg hc, show actualSextic (Ideal.span {p}) hg ^ 5 = (actualSextic (Ideal.span {p}) hg)⁻¹ by
          symm
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_succ']
          exact actualSextic_six (Ideal.span {p}) hg hc]
    have hi := primeGauss_inverse_pair p hp.ne_zero (actualSextic (Ideal.span {p}) hg) (by
        intro h
        have hdiv := (actualSextic_pow_eq_one_iff _ hg hc 1).mp (by simpa using h)
        norm_num at hdiv)
    have hω : actualSextic (Ideal.span {p}) hg (-1) ≠ 0 :=
      (actualSextic (Ideal.span {p}) hg).apply_ne_zero_iff.mpr isUnit_one.neg
    grind
  · rw [ite_eq_right hm]
    by_cases hm0 : m=0
    · grind
    · rw [ite_eq_left ⟨rfl, by omega⟩, gaussValuationTable,
        ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
