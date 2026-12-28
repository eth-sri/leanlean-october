module

public import OAI.NumberTheory.DirichletL.Detector.CongruenceScalar

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePrimePower

open CubicEisenstein GaussianShiftedPartition

local notation "O" => ActualEisensteinCubic.O

section
variable (p : O) (hp : Prime p) (χ : MulChar (O ⧸ Ideal.span {p}) ℂ) (n k : ℕ)

section
variable (h : O)

theorem primePowerGauss_lift_add :
    primePowerGauss p hp.ne_zero χ (n+k) (p^k*h) =
      Ideal.absNorm (Ideal.span {p}) ^k * primePowerGauss p hp.ne_zero χ n h := by
  by_cases hd : p^n ∣ h
  · obtain ⟨a, rfl⟩ := hd
    rw [show p^k*(p^n*a) = p^(n+k)*a by ring, primePowerGauss_lift, primePowerGauss_lift, pow_add]
    ring
  · rw [primePowerGauss_zero_off_support _ _ _ _ _ (by
        rwa [pow_add, mul_comm (p^n) (p^k), mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)]),
      primePowerGauss_zero_off_support _ _ _ _ _ hd, mul_zero]

theorem gauss_exactQuotient_lift :
    (if hd : p^k ∣ h then primePowerGauss p hp.ne_zero χ n (exactQuotient h (p^k) hd) else 0) =
      ((Ideal.absNorm (Ideal.span {p}):ℂ)^k)⁻¹ * primePowerGauss p hp.ne_zero χ (n+k) h := by
  by_cases hd : p^k ∣ h
  · rw [dite_eq_left hd]
    conv_rhs => rw [exactQuotient_spec h (p^k) hd]
    rw [primePowerGauss_lift_add p hp, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero))), one_mul]
  · rw [dite_eq_right hd]
    have hnd : ¬p^(n+k) ∣ h := by
      intro he
      exact hd ((show p^k ∣ p^(n+k) from ⟨p^n, by ring⟩).trans he)
    rw [primePowerGauss_zero_off_support _ _ _ _ _ hnd, mul_zero]

end

theorem positiveScalar_full_lift (j) (hk : k ≠ 0) :
    positiveScalar p hp.ne_zero χ n k j =
      ((Ideal.absNorm (Ideal.span {p}):ℂ)^k)⁻¹ *
        ∑' d : O ⧸ Ideal.span {p^k},
          (χ^k) (Ideal.Quotient.mk _ (representative (p^k) d)) *
            primePowerGauss p hp.ne_zero (χ^(n+1)) (n+k)
              (p^j-p^(n+1)*representative (p^k) d) := by
  rw [positiveScalar, ite_eq_right hk, ← tsum_mul_left]
  grind [gauss_exactQuotient_lift]

end

lemma quotientTrace_split_frequency (a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (H d v) :
    quotientTrace (a*b) (mul_ne_zero ha hb) (Ideal.Quotient.mk _ ((H-b*d)*v)) =
      quotientTrace (a*b) (mul_ne_zero ha hb) (Ideal.Quotient.mk _ (H*v)) *
        quotientTrace a ha (Ideal.Quotient.mk _ (-v *d)) := by
  have hs := quotientTrace_conductor_scale a b (-v *d) ha hb 1
  simp only [mul_one, map_one] at hs
  rw [show (H-b*d)*v = H*v+b*(-v *d) by ring, map_add, AddChar.map_add_eq_mul, hs]

def quotientFourier (p c : O) (hc : c ≠ 0)
    (χ : MulChar (O ⧸ Ideal.span {p}) ℂ) (H)  :=
  ∑' d : O ⧸ Ideal.span {c}, χ (Ideal.Quotient.mk _ (representative c d)) *
    quotientTrace c hc (Ideal.Quotient.mk _ (H*representative c d))

lemma primePowerGauss_eq_quotientFourier (p) (hp : p ≠ 0)
    (χ) (n) (H) :
    primePowerGauss p hp χ n H =
      quotientFourier p (p*p^n) (mul_ne_zero hp (pow_ne_zero _ hp)) χ H := by
  apply tsum_congr
  intro d
  rw [show conductorReduction p (p^n) d = Ideal.Quotient.mk (Ideal.span {p}) (representative (p*p^n) d) by
      conv_lhs => rw [← representative_spec (p*p^n) d]
      rfl, show Ideal.Quotient.mk (Ideal.span {p*p^n}) (H*representative (p*p^n) d) = Ideal.Quotient.mk _ H*d by rw [map_mul, representative_spec]]
