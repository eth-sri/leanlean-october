module

public import OAI.NumberTheory.DirichletL.Detector.ScalarTable
public import OAI.NumberTheory.DirichletL.Detector.PrimeConstants

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePrimePower
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge
variable (p : Eis) (hp : Prime p) [(⟮p⟯ : EisIdeal).IsMaximal]
  (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
include hc

section
variable (r m : ℕ)

theorem unramified_even_kzero :
    positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) (6*r+5) 0 (6*m) =
      if r+1 ≤ m then
        (Ideal.absNorm ⟮p⟯:ℂ)^(6*r+5) * ((Ideal.absNorm ⟮p⟯:ℂ)-1)
      else 0 := by
  rw [positiveScalar_kzero, actualSextic_primePowerGauss_at_pow p hp hg hc,
    ite_eq_left (by omega : 6 ∣ 6*r+5+1)]
  by_cases hm : r+1 ≤ m
  · rw [ite_eq_left hm, ite_eq_left <| by omega, ite_eq_left <| by omega, pow_succ]
    ring
  grind

theorem unramified_squarefree_kzero :
    positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) (6*r) 0 (6*m) =
      if m=r then (Ideal.absNorm ⟮p⟯:ℂ)^(6*r) *
        primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg) 1 else 0 := by
  rw [positiveScalar_kzero, actualSextic_primePowerGauss_at_pow p hp hg hc,
    ite_eq_right (by omega : ¬6 ∣ 6*r+1), actualSextic_pow_six_mul_add _ hg hc, pow_one]
  by_cases hm : m=r
  · simp
  simp

theorem unramified_squarefree_kone :
    positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) (6*r) 1 (6*m) =
      if r<m then
        (actualSextic ⟮p⟯ hg <| -1)⁻¹ *
          primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg) 1 *
          ((Ideal.absNorm ⟮p⟯:ℂ)^(6*r) * ((Ideal.absNorm ⟮p⟯:ℂ)-1))
      else 0 := by
  rw [positiveScalar_actual_table p hp hg hc, ite_eq_right (by decide : (1:ℕ) ≠ 0)]
  by_cases hm : r<m
  · rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left hm, gaussValuationTable,
      ite_eq_left (by omega : 6 ∣ 6*r), ite_eq_left <| by omega, ite_eq_left <| by omega, pow_succ]
    ring
  · rw [ite_eq_right hm]
    by_cases hm0 : m=0
    · rw [ite_eq_right <| by omega]
    · rw [ite_eq_left ⟨rfl, by omega⟩, gaussValuationTable,
        ite_eq_left (by omega : 6 ∣ 6*r), ite_eq_right <| by omega, ite_eq_right <| by omega, sub_self, mul_zero]

end

theorem unramified_odd_zero (r m k d : ℕ) (hd : d=2 ∨ d=3) :
    positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) (6*r+d) k (6*m) = 0 := by
  rw [positiveScalar_actual_table p hp hg hc]
  split_ifs with hk hk1
  · rw [gaussValuationTable, ite_eq_right <| by omega,
      ite_eq_right <| by omega]
  · rw [gaussValuationTable, ite_eq_right <| by omega,
      ite_eq_right <| by omega, mul_zero]
  · rfl

theorem unramified_even_kone (r m : ℕ) :
    positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) (6*r+5) 1 (6*m) =
      if m=r+1 then (Ideal.absNorm ⟮p⟯:ℂ)^(6*r+6) else 0 := by
  rw [positiveScalar_actual_table p hp hg hc, ite_eq_right (by decide : (1:ℕ) ≠ 0)]
  by_cases hm : m=r+1
  · subst m
    rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left rfl, gaussValuationTable,
      ite_eq_right (by omega : ¬6 ∣ 6*r+5), ite_eq_left <| by omega,
      actualSextic_pow_six_mul_add _ hg hc, actualSextic_fifth_inverse _ hg hc]
    have hχ : actualSextic ⟮p⟯ hg ≠ 1 := by
      intro h
      have hdiv := actualSextic_pow_eq_one_iff _ hg hc 1 |>.mp <| by simpa using h
      norm_num at hdiv
    have hi := primeGauss_inverse_pair p hp.ne_zero (actualSextic ⟮p⟯ hg) hχ
    have hω :=
      actualSextic ⟮p⟯ hg |>.apply_ne_zero_iff.mpr (isUnit_one.neg : IsUnit (-1 : Eis ⧸ ⟮p⟯))
    grind
  · rw [ite_eq_right hm]
    by_cases hm0 : m=0
    · rw [ite_eq_right <| by omega]
    · rw [ite_eq_left ⟨rfl, by omega⟩, gaussValuationTable,
        ite_eq_right (by omega : ¬6 ∣ 6*r+5), ite_eq_right <| by omega, mul_zero]

end OAI.SevenEighths.ProbePrimePower
