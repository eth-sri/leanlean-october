module

public import OAI.NumberTheory.DirichletL.Detector.LiftedFourier

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePrimePower
open scoped Classical
open ActualEisensteinCubic CubicEisenstein GaussianShiftedPartition

section
variable (p : Eis) (hp : Prime p) [(⟮p⟯ : EisIdeal).IsMaximal]

theorem higher_convolution_zero
    (χ ξ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (n m : ℕ) (H : Eis) :
    (∑' d : Eis ⧸ ⟮p^(m+2)⟯,
      χ (Ideal.Quotient.mk _ <| representative (p^(m+2)) d) *
        primePowerGauss p hp.ne_zero ξ (n+(m+2))
          (H-p^(n+1)*representative (p^(m+2)) d)) = 0 := by
  let : Finite <| Eis ⧸ ⟮p^(m+2)⟯ :=
    ConcreteTraceCRT.finite_quotient_span <| pow_ne_zero _ hp.ne_zero
  let : Fintype <| Eis ⧸ ⟮p^(m+2)⟯ := Fintype.ofFinite _
  let : Finite <| Eis ⧸ ⟮p*p^(n+(m+2))⟯ :=
    ConcreteTraceCRT.finite_quotient_span <| mul_ne_zero hp.ne_zero <| pow_ne_zero _ hp.ne_zero
  let : Fintype <| Eis ⧸ ⟮p*p^(n+(m+2))⟯ := Fintype.ofFinite _
  have hmod : p*p^(n+(m+2)) = p^(m+2)*p^(n+1) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hinner (V : Eis) : (∑' d : Eis ⧸ ⟮p^(m+2)⟯,
      χ (Ideal.Quotient.mk _ <| representative (p^(m+2)) d) *
        quotientTrace (p^(m+2)) (pow_ne_zero _ hp.ne_zero)
          (Ideal.Quotient.mk _ <| (-V)*representative (p^(m+2)) d)) =
      primePowerGauss p hp.ne_zero χ (m+1) (-V) := by
    change quotientFourier p (p^(m+2)) (pow_ne_zero _ hp.ne_zero) χ (-V) = _
    rw [primePowerGauss_eq_quotientFourier]
    apply quotientFourier_congr
    rw [← pow_succ']
  unfold primePowerGauss conductorFourier
  simp_rw [tsum_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y hy
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
  change (∑ d : Eis ⧸ ⟮p^(m+2)⟯,
    χ (Ideal.Quotient.mk _ <| representative (p^(m+2)) d) *
      (ξ (Ideal.Quotient.mk _ v) *
        quotientTrace (p*p^(n+(m+2))) _
          (Ideal.Quotient.mk _ (H-p^(n+1)*representative (p^(m+2)) d)*Ideal.Quotient.mk _ v))) = 0
  have ht (d : Eis ⧸ ⟮p^(m+2)⟯) :
      quotientTrace (p*p^(n+(m+2))) (mul_ne_zero hp.ne_zero <| pow_ne_zero _ hp.ne_zero)
        (Ideal.Quotient.mk _ <| (H-p^(n+1)*representative (p^(m+2)) d)*v) =
      quotientTrace (p*p^(n+(m+2))) (mul_ne_zero hp.ne_zero <| pow_ne_zero _ hp.ne_zero)
        (Ideal.Quotient.mk _ <| H*v) *
      quotientTrace (p^(m+2)) (pow_ne_zero _ hp.ne_zero)
        (Ideal.Quotient.mk _ <| (-v)*representative (p^(m+2)) d) := by
    have ht := quotientTrace_split_frequency (p^(m+2)) (p^(n+1))
      (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero) H
      (representative (p^(m+2)) d) v
    simp only [quotientTrace_mk] at ht ⊢
    simpa only [← hmod] using ht
  simp_rw [← map_mul, ht]
  calc
    _ = ξ (Ideal.Quotient.mk _ v) *
        quotientTrace (p*p^(n+(m+2))) (mul_ne_zero hp.ne_zero <| pow_ne_zero _ hp.ne_zero)
          (Ideal.Quotient.mk _ <| H*v) *
        ∑ d : Eis ⧸ ⟮p^(m+2)⟯,
          χ (Ideal.Quotient.mk _ <| representative (p^(m+2)) d) *
            quotientTrace (p^(m+2)) (pow_ne_zero _ hp.ne_zero)
              (Ideal.Quotient.mk _ <| (-v)*representative (p^(m+2)) d) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = quotientTrace (p*p^(n+(m+2))) (mul_ne_zero hp.ne_zero <| pow_ne_zero _ hp.ne_zero)
          (Ideal.Quotient.mk _ <| H*v) *
        (ξ (Ideal.Quotient.mk _ v) * primePowerGauss p hp.ne_zero χ (m+1) (-v)) := by
      have hi := hinner v
      rw [tsum_fintype] at hi
      rw [hi]
      ring
  rw [higher_outer_lift_annihilated p hp.ne_zero χ ξ (by omega : 0 < m+1) v, mul_zero]

theorem positiveScalar_kge_two
    (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (n m j : ℕ) :
    positiveScalar p hp.ne_zero χ n (m+2) j = 0 := by
  rw [positiveScalar_full_lift p hp χ n (m+2) j <| by omega,
    higher_convolution_zero p hp (χ^(m+2)) (χ^(n+1)) n m <| p^j, mul_zero]

end
open CompletedGauss ConcretePrimeRowBridge

def gaussValuationTable (Q G : ℂ) (r n j : ℕ) : ℂ :=
  if 6 ∣ r then (if n+1 ≤ j then Q^(n+1) else 0) - (if n ≤ j then Q^n else 0)
  else if j=n then Q^n*G else 0

variable (p : Eis)

section
variable (hp : Prime p) [(⟮p⟯ : EisIdeal).IsMaximal] (hg : goodLambda ∉ ⟮p⟯)
  (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
include hc

theorem actualSextic_gaussValuationTable (r n j : ℕ) :
    primePowerGauss p hp.ne_zero (actualSextic ⟮p⟯ hg ^ r) n (p^j) =
      gaussValuationTable (Ideal.absNorm ⟮p⟯)
        (primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg ^ r) 1) r n j :=
  actualSextic_primePowerGauss_at_pow p hp hg hc r n j

theorem positiveScalar_actual_table (n k j : ℕ) :
    let χ := actualSextic ⟮p⟯ hg
    let Q : ℂ := Ideal.absNorm ⟮p⟯
    positiveScalar p hp.ne_zero χ n k j =
      if k=0 then gaussValuationTable Q (primeGauss p hp.ne_zero (χ^(n+1)) 1) (n+1) n j
      else if k=1 ∧ 1 ≤ j then
        (χ <| -1)⁻¹ * primeGauss p hp.ne_zero χ 1 *
          gaussValuationTable Q (primeGauss p hp.ne_zero (χ^n) 1) n n (j-1)
      else 0 := by
  dsimp only
  rcases k with _ | k
  · rw [ite_eq_left rfl, positiveScalar_kzero, actualSextic_gaussValuationTable p hp hg hc]
  rcases k with _ | k
  · rcases j with _ | j
    · exact positiveScalar_kone_jzero p hp _ n
    · rw [ite_eq_right (by omega : (1:ℕ) ≠ 0), ite_eq_left ⟨rfl, by omega⟩,
        positiveScalar_kone p hp.ne_zero, MulChar.inv_apply_eq_inv',
        actualSextic_gaussValuationTable p hp hg hc]
      simp
  · rw [ite_eq_right <| by omega, ite_eq_right <| by omega, positiveScalar_kge_two p hp]

end

theorem zero_index_scalar (_hp : Prime p)
    [(⟮p⟯ : EisIdeal).IsMaximal]
    (χ : MulChar (Eis ⧸ ⟮p⟯) ℂ) (k j : ℕ) (_hk : k ≠ 0) :
    (χ^k) (Ideal.Quotient.mk _ <| p^j) = if j=0 then 1 else 0 := by
  by_cases hj : j=0
  · simp [hj]
  · rw [ite_eq_right hj]
    have hz : Ideal.Quotient.mk ⟮p⟯ (p^j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mem_span_singleton.mpr <| dvd_pow_self p hj
    rw [hz, MulChar.map_zero]

end OAI.SevenEighths.ProbePrimePower
