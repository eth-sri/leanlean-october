module

public import OAI.NumberTheory.DirichletL.Detector.ScalarVanishing

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePrimePower

open CompletedGauss ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

def gaussValuationTable (Q G : ℂ) (r n j)  :=
  if 6 ∣ r then (if n+1 ≤ j then Q^(n+1) else 0) - if n ≤ j then Q^n else 0
  else if j=n then Q^n*G else 0

variable (p : O)

section
variable (hp : Prime p) [(Ideal.span {p} : Ideal O).IsMaximal] (hg : goodLambda ∉ Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
include hc

theorem actualSextic_gaussValuationTable
    (r n j) :
    primePowerGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg ^ r) n (p^j) =
      gaussValuationTable (Ideal.absNorm (Ideal.span {p}))
        (primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg ^ r) 1) r n j :=
  actualSextic_primePowerGauss_at_pow p hp hg hc r n j

theorem positiveScalar_actual_table
    (n k j) :
    let χ := actualSextic (Ideal.span {p}) hg
    let Q : ℂ := Ideal.absNorm (Ideal.span {p})
    positiveScalar p hp.ne_zero χ n k j =
      if k=0 then gaussValuationTable Q (primeGauss p hp.ne_zero (χ^(n+1)) 1) (n+1) n j
      else if k=1 ∧ 1 ≤ j then
        (χ (-1))⁻¹ * primeGauss p hp.ne_zero χ 1 *
          gaussValuationTable Q (primeGauss p hp.ne_zero (χ^n) 1) n n (j-1)
      else 0 := by
  dsimp only
  rcases k with _ | k
  · rw [ite_eq_left rfl, positiveScalar_kzero, actualSextic_gaussValuationTable p hp hg hc]
  rcases k with _ | k
  · rcases j with _ | j
    · exact positiveScalar_kone_jzero p hp _ n
    · rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega⟩,
        positiveScalar_kone p hp.ne_zero, MulChar.inv_apply_eq_inv',
        actualSextic_gaussValuationTable p hp hg hc]
      simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), positiveScalar_kge_two p hp]

end

theorem zero_index_scalar (_hp : Prime p)
    [(Ideal.span {p} : Ideal O).IsMaximal]
    (χ : MulChar (O ⧸ Ideal.span {p}) ℂ) (k j) (_hk : k ≠ 0) :
    (χ^k) (Ideal.Quotient.mk _ (p^j)) = if j=0 then 1 else 0 := by
  by_cases hj : j=0
  · simp [hj]
  · rw [ite_eq_right hj, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_pow_self p hj)), MulChar.map_zero]
