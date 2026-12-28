module

public import OAI.NumberTheory.DirichletL.Detector.LocalPhysical
public import OAI.NumberTheory.DirichletL.Detector.SourceLocal

public section

namespace OAI.SevenEighths.ProbePhysical

open ConcretePrimeRowBridge CanonicalRowCompletion GaussianShiftedPartition ProbeEuler

local notation "O" => ActualEisensteinCubic.O

lemma outerQuotient_mk (s H) :
    outerQuotient s (Ideal.Quotient.mk _ H)=idealRowHom H (Ideal.span {s}) := by
  unfold outerQuotient
  apply idealRowHom_congr_mod
  exact Ideal.Quotient.eq.mp (representative_spec _ _)

theorem bareCongruenceCoefficient_all_prime_powers (p : O) (hp : Prime p)
    [(Ideal.span {p}:Ideal O).IsMaximal] (hg : goodLambda∉Ideal.span {p}) (t k j : ℕ) :
    bareCongruenceCoefficient (p^t) (p^k) (pow_ne_zero _ hp.ne_zero) (p^j) =
      sourceScalar p hp hg t k j := by
  cases t with
  | zero =>
    simp only [pow_zero]
    rw [bareCongruenceCoefficient_inner_one _ (pow_ne_zero _ hp.ne_zero), outerQuotient_mk]
    unfold sourceScalar
    rw [ite_eq_left rfl]
    by_cases hk : k=0
    · subst k
      simp only [pow_zero, Ideal.span_singleton_one, ← Ideal.one_eq_top, map_one, ite_true]
    · rw [ite_eq_right hk, ← Ideal.span_singleton_pow, map_pow, idealRowHom_prime _ _ hg,
        MulChar.pow_apply' _ hk]
  | succ n =>
    rw [show bareCongruenceCoefficient (p^(n+1)) (p^k) (pow_ne_zero _ hp.ne_zero) (p^j) = OAI.SevenEighths.ProbePrimePower.positiveScalar p hp.ne_zero (OAI.CompletedGauss.actualSextic (Ideal.span {p}) hg) n k j by
        by_cases hk : k=0
        · subst k
          rw [pow_zero, bareCongruenceCoefficient_outer_one, sexticGauss_prime_power p hp hg,
            OAI.SevenEighths.ProbePrimePower.positiveScalar_kzero]
        · unfold bareCongruenceCoefficient congruenceCoefficient
          rw [OAI.SevenEighths.ProbePrimePower.positiveScalar, ite_eq_right hk]
          apply tsum_congr
          intro d
          rw [outerQuotient_prime_power p hg k hk]
          split_ifs with hd
          · rw [rawFourier_outer, sexticGauss_prime_power p hp hg]
          · ring]
    simp only [sourceScalar, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel]
