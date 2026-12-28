module

public import OAI.NumberTheory.DirichletL.Detector.UnramifiedScalar

public section

namespace OAI.SevenEighths.ProbePrimePower

open CompletedGauss ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (hp : Prime p) [(Ideal.span {p} : Ideal O).IsMaximal]
  (hg : goodLambda ∉ Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2)

include hc

theorem row_squarefree_kone (r m j) (hj : j<6) :
    positiveScalar p hp.ne_zero (actualSextic (Ideal.span {p}) hg) (6*r) 1 (j+6*m) =
      (actualSextic (Ideal.span {p}) hg (-1))⁻¹ *
        primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg) 1 *
        if 6*r+1<j+6*m then
          Ideal.absNorm (Ideal.span {p}) ^(6*r)*((Ideal.absNorm (Ideal.span {p}):ℂ)-1)
        else if j=1 ∧ m=r then - Ideal.absNorm (Ideal.span {p}) ^(6*r) else 0 := by
  rw [positiveScalar_actual_table p hp hg hc,ite_eq_right (by decide)]
  by_cases hpos : 1≤j+6*m
  · rw [ite_eq_left ⟨rfl,hpos⟩,gaussValuationTable,ite_eq_left (by omega)]
    congr 1
    grind
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),mul_zero]
