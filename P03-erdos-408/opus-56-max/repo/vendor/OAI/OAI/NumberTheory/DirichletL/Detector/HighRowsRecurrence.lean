module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsScalar

public section

namespace OAI.SevenEighths.ProbePrimePower

open CompletedGauss ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

lemma gaussValuationTable_step_six (Q G) (r n j) :
    gaussValuationTable Q G (r+6) (n+6) (j+6)=Q^6*gaussValuationTable Q G r n j := by
  simp only [gaussValuationTable,show 6∣r+6 ↔ 6∣r by omega,show n+6+1≤j+6 ↔ n+1≤j by omega,show n+6≤j+6 ↔ n≤j by omega,show j+6=n+6 ↔ j=n by omega]
  grind

theorem positiveScalar_step_six (p) (hp : Prime p)
    [(Ideal.span {p} : Ideal O).IsMaximal]
    (hg : goodLambda ∉ Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
    (n k j) :
    positiveScalar p hp.ne_zero (actualSextic (Ideal.span {p}) hg) (n+6) k (j+6)=
      Ideal.absNorm (Ideal.span {p}) ^6*
        positiveScalar p hp.ne_zero (actualSextic (Ideal.span {p}) hg) n k j := by
  rw [positiveScalar_actual_table p hp hg hc,positiveScalar_actual_table p hp hg hc]
  have hp6 (a : ℕ) : actualSextic (Ideal.span {p}) hg^(a+6)=
      actualSextic (Ideal.span {p}) hg^a := by
    rw [pow_add,actualSextic_six _ hg hc,mul_one]
  by_cases hk : k=0
  · grind [gaussValuationTable_step_six]
  · simp only [ite_eq_right hk]
    by_cases hk1 : k=1
    · subst k
      by_cases hj : 1≤j
      · rw [ite_eq_left ⟨rfl,by omega⟩,ite_eq_left ⟨rfl,hj⟩,hp6,
          show j+6-1= j-1 +6 by omega,gaussValuationTable_step_six]
        ring
      · have hz : j=0 := by omega
        subst j
        simp only [gaussValuationTable]
        split_ifs <;> simp_all ; omega
    grind
