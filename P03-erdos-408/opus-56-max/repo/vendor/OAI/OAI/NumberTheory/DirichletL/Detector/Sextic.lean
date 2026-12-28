module

public import OAI.NumberTheory.DirichletL.Detector.GaussValuation
public import OAI.NumberTheory.DirichletL.Moments.Canonical

public section

namespace OAI.SevenEighths.ProbePrimePower

open CompletedGauss ConcretePrimeRowBridge CubicEisenstein

local notation "O" => ActualEisensteinCubic.O

theorem actualSextic_pow_eq_one_iff (P : Ideal O) [P.IsMaximal]
    (hg : goodLambda ∉ P) (hc : ringChar (O ⧸ P) ≠ 2) (n) :
    actualSextic P hg ^ n = 1 ↔ 6 ∣ n := by
  rw [← orderOf_dvd_iff_pow_eq_one, CenteredMomentCanonical.actualSextic_order_six P hg hc]

theorem actualSextic_primePowerGauss_at_pow (p) (hp : Prime p)
    [(Ideal.span {p} : Ideal O).IsMaximal]
    (hg : goodLambda ∉ Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
    (r n j) :
    primePowerGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg ^ r) n (p ^ j) =
      if 6 ∣ r then
        (if n + 1 ≤ j then (Ideal.absNorm (Ideal.span {p}) : ℂ) ^ (n + 1) else 0) -
        if n ≤ j then (Ideal.absNorm (Ideal.span {p}) : ℂ) ^ n else 0
      else if j = n then Ideal.absNorm (Ideal.span {p}) ^ n *
        primeGauss p hp.ne_zero (actualSextic (Ideal.span {p}) hg ^ r) 1 else 0 := by
  by_cases hr : 6 ∣ r
  · rw [ite_eq_left hr, (actualSextic_pow_eq_one_iff _ hg hc r).mpr hr]
    apply primePowerGauss_at_pow_principal p hp
    simpa using (show (quotientTrace p hp.ne_zero).IsPrimitive from GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive p hp.ne_zero)  one_ne_zero
  · rw [ite_eq_right hr]
    by_cases he : j = n
    · subst j
      rw [ite_eq_left rfl]
      simpa  using primePowerGauss_lift p hp.ne_zero (OAI.CompletedGauss.actualSextic (Ideal.span {p}) hg ^ r) n 1
    rw [ite_eq_right he]
    rcases lt_or_gt_of_ne he with hjn | hnj
    · apply primePowerGauss_zero_off_support
      rw [pow_dvd_pow_iff hp.ne_zero hp.not_isUnit]
      omega
    · rw [show p ^ j = p ^ n * p ^ (j - n) by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hnj)]]
      apply primePowerGauss_nonprincipal_extra_divisibility p hp.ne_zero (OAI.CompletedGauss.actualSextic (Ideal.span {p}) hg ^ r) (fun h => hr ((actualSextic_pow_eq_one_iff _ hg hc r).mp h))
      exact dvd_pow_self p (by omega)
