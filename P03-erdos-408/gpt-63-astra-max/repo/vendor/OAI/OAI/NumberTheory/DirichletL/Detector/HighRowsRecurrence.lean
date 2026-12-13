module

public import OAI.NumberTheory.DirichletL.Detector.UnramifiedScalar

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePrimePower

section
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge
variable (p : Eis) (hp : Prime p) [(⟮p⟯ : EisIdeal).IsMaximal]
  (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
include hc

variable (r m j : ℕ) (hj : j<6)
include hj

theorem row_even_kzero :
    positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) (6*r+5) 0 (j+6*m) =
      if r+1≤m then
        (Ideal.absNorm ⟮p⟯:ℂ)^(6*r+5)*((Ideal.absNorm ⟮p⟯:ℂ)-1)
      else if j=5 ∧ m=r then -(Ideal.absNorm ⟮p⟯:ℂ)^(6*r+5) else 0 := by
  rw [positiveScalar_kzero,actualSextic_primePowerGauss_at_pow p hp hg hc,
    ite_eq_left (by omega : 6∣6*r+5+1)]
  by_cases hm : r+1≤m
  · rw [ite_eq_left hm,ite_eq_left <| by omega,ite_eq_left <| by omega,pow_succ]
    ring
  grind

theorem row_squarefree_kone :
    positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) (6*r) 1 (j+6*m) =
      (actualSextic ⟮p⟯ hg <| -1)⁻¹ *
        primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg) 1 *
        (if 6*r+1<j+6*m then
          (Ideal.absNorm ⟮p⟯:ℂ)^(6*r)*((Ideal.absNorm ⟮p⟯:ℂ)-1)
        else if j=1 ∧ m=r then -(Ideal.absNorm ⟮p⟯:ℂ)^(6*r) else 0) := by
  rw [positiveScalar_actual_table p hp hg hc,ite_eq_right (by decide : (1:ℕ)≠0)]
  by_cases hpos : 1≤j+6*m
  · rw [ite_eq_left ⟨rfl,hpos⟩,gaussValuationTable,ite_eq_left (by omega : 6∣6*r)]
    congr 1
    by_cases hb : 6*r+1<j+6*m
    · grind
    grind
  · rw [ite_eq_right <| by omega,ite_eq_right <| by omega,ite_eq_right <| by omega,mul_zero]

end
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge

lemma gaussValuationTable_step_six (Q G : ℂ) (r n j : ℕ) :
    gaussValuationTable Q G (r+6) (n+6) (j+6)=Q^6*gaussValuationTable Q G r n j := by
  have hd : 6∣r+6 ↔ 6∣r := by omega
  have hle : n+6+1≤j+6 ↔ n+1≤j := by omega
  have hle' : n+6≤j+6 ↔ n≤j := by omega
  simp only [gaussValuationTable,hd,hle,hle',show j+6=n+6 ↔ j=n by omega]
  split_ifs <;> simp [pow_add] <;> ring

variable (p : Eis) (hp : Prime p) [(⟮p⟯ : EisIdeal).IsMaximal]
  (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2) (n k j : ℕ)
include hc

theorem positiveScalar_step_six :
    positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) (n+6) k (j+6)=
      (Ideal.absNorm ⟮p⟯:ℂ)^6*
        positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) n k j := by
  rw [positiveScalar_actual_table p hp hg hc,positiveScalar_actual_table p hp hg hc]
  have hp6 (a : ℕ) : actualSextic ⟮p⟯ hg^(a+6)=
      actualSextic ⟮p⟯ hg^a := by
    rw [pow_add,actualSextic_six _ hg hc,mul_one]
  by_cases hk : k=0
  · simp only [hk,ite_true]
    rw [show n+6+1=n+1+6 by omega,hp6,gaussValuationTable_step_six]
  · simp only [ite_eq_right hk]
    by_cases hk1 : k=1
    · subst k
      by_cases hj : 1≤j
      · rw [ite_eq_left ⟨rfl,by omega⟩,ite_eq_left ⟨rfl,hj⟩,hp6,
          show j+6-1=j-1+6 by omega,gaussValuationTable_step_six]
        ring
      · have hz : j=0 := by omega
        subst j
        simp only [show (1:ℕ)≤0+6 by omega,show ¬(1:ℕ)≤0 by omega,
          and_true,and_false,ite_true,ite_false,mul_zero]
        simp only [gaussValuationTable]
        split_ifs <;> simp_all ; omega
    grind

theorem positiveScalar_zero_below (hj : j<n) :
    positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) n k j=0 := by
  rw [positiveScalar_actual_table p hp hg hc]
  split_ifs with hk hk1
  · simp only [gaussValuationTable]
    split_ifs <;> simp_all <;> omega
  · have hbelow : j-1<n := by omega
    rw [show gaussValuationTable (Ideal.absNorm ⟮p⟯)
        (primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg^n) 1) n n (j-1)=0 by
      simp only [gaussValuationTable]
      split_ifs <;> simp_all <;> omega,mul_zero]
  · rfl

end OAI.SevenEighths.ProbePrimePower
