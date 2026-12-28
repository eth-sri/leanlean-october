module

public import OAI.NumberTheory.DirichletL.Detector.PrimePower

public section

namespace OAI.SevenEighths.ProbePrimePower

open CubicEisenstein

local notation "O" => ActualEisensteinCubic.O

theorem primePowerGauss_at_pow_principal (p) (hp : Prime p)
    [(Ideal.span {p} : Ideal O).IsMaximal]
    (hψ : quotientTrace p hp.ne_zero ≠ 1) (n j) :
    primePowerGauss p hp.ne_zero 1 n (p ^ j) =
      (if n + 1 ≤ j then (Ideal.absNorm (Ideal.span {p}) : ℂ) ^ (n + 1) else 0) -
      if n ≤ j then (Ideal.absNorm (Ideal.span {p}) : ℂ) ^ n else 0 := by
  let : Field (O ⧸ Ideal.span {p}) := Ideal.Quotient.field _
  let : Finite (O ⧸ Ideal.span {p}) := ConcreteTraceCRT.finite_quotient_span hp.ne_zero
  have hcard : Nat.card (O ⧸ Ideal.span {p})ˣ =
      (Ideal.absNorm (Ideal.span {p}) : ℂ) - 1 := by
    rw [Nat.card_units, Nat.cast_sub Nat.card_pos,
      Nat.cast_one]
    rfl
  rcases lt_trichotomy j n with hjn | he | hnj
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
    apply primePowerGauss_zero_off_support
    rw [pow_dvd_pow_iff hp.ne_zero hp.not_isUnit]
    omega
  · subst j
    simpa only [mul_one, ite_eq_right (by simpa only [isUnit_iff_dvd_one] using hp.not_isUnit), ite_eq_right (Nat.not_succ_le_self n),
      ite_eq_left (le_refl n), zero_sub, mul_neg_one] using
      primePowerGauss_principal p hp.ne_zero hψ n 1
  · have hle : n ≤ j := by omega
    rw [show p ^ j = p ^ n * p ^ (j - n) by rw [← pow_add, Nat.add_sub_of_le hle], primePowerGauss_principal, ite_eq_left (dvd_pow_self p (by omega)), ite_eq_left (by omega),
      ite_eq_left hle, hcard, pow_succ]
    ring
    exact hψ
