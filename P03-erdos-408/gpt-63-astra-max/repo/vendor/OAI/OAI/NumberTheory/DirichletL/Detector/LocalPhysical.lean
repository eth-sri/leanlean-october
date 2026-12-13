module

public import OAI.NumberTheory.DirichletL.Detector.PhysicalCRT
public import OAI.NumberTheory.DirichletL.Detector.ScalarTable

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge CanonicalRowCompletion
open CubicEisenstein GaussianShiftedPartition ProbePrimePower ConcreteTraceCRT

section
variable (p : Eis)

lemma outerQuotient_prime_power [(⟮p⟯:EisIdeal).IsMaximal]
    (hg : goodLambda∉⟮p⟯) (k : ℕ) (hk : k≠0) (d : Eis ⧸ ⟮p^k⟯) :
    outerQuotient (p^k) d =
      (actualSextic ⟮p⟯ hg ^ k)
        (Ideal.Quotient.mk _ <| representative (p^k) d) := by
  unfold outerQuotient
  rw [← Ideal.span_singleton_pow, map_pow, idealRowHom_prime _ _ hg, MulChar.pow_apply' _ hk]

variable (hp : Prime p) [(⟮p⟯:EisIdeal).IsMaximal] (hg : goodLambda∉⟮p⟯)

lemma sexticGauss_prime_power (n : ℕ) (H : Eis) :
    sexticGauss (p^(n+1)) (pow_ne_zero _ hp.ne_zero) H =
      primePowerGauss p hp.ne_zero (actualSextic ⟮p⟯ hg^(n+1)) n H := by
  have he : sexticGauss (p^(n+1)) (pow_ne_zero _ hp.ne_zero) H =
      quotientFourier p (p^(n+1)) (pow_ne_zero _ hp.ne_zero)
        (actualSextic ⟮p⟯ hg^(n+1)) H := by
    unfold sexticGauss quotientFourier
    apply tsum_congr
    intro d
    have hc := outerQuotient_prime_power p hg (n+1) (by omega) d
    change idealRowHom (representative (p^(n+1)) d) ⟮p^(n+1)⟯ = _ at hc
    rw [hc,
      Ideal.Quotient.mk ⟮p^(n+1)⟯ |>.map_mul, representative_spec]
  rw [he, primePowerGauss_eq_quotientFourier]
  ring

theorem bareCongruenceCoefficient_prime_power_pos (n k j : ℕ) (hk : k≠0) :
    bareCongruenceCoefficient (p^(n+1)) (p^k) (pow_ne_zero _ hp.ne_zero) (p^j) =
      positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) n k j := by
  unfold bareCongruenceCoefficient congruenceCoefficient
  rw [positiveScalar, ite_eq_right hk]
  apply tsum_congr
  intro d
  rw [outerQuotient_prime_power p hg k hk]
  split_ifs with hd
  · rw [rawFourier_outer, sexticGauss_prime_power p hp hg]
  · ring

end

lemma sexticGauss_one (H : Eis) : sexticGauss 1 one_ne_zero H=1 := by
  let : Subsingleton <| Eis ⧸ ⟮(1:Eis)⟯ := by
    simp
  let : Unique <| Eis ⧸ ⟮(1:Eis)⟯ := uniqueOfSubsingleton 0
  let : Fintype <| Eis ⧸ ⟮(1:Eis)⟯ := Fintype.ofFinite _
  unfold sexticGauss
  have hrow (d : Eis ⧸ ⟮(1:Eis)⟯) :
      idealRowHom (representative 1 d) ⟮(1:Eis)⟯=1 := by
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, map_one]
  simp only [hrow, one_mul]
  have ht (d : Eis ⧸ ⟮(1:Eis)⟯) :
      quotientTrace 1 one_ne_zero (Ideal.Quotient.mk _ H*d)=1 := by
    rw [Subsingleton.elim (Ideal.Quotient.mk _ H*d) 0, AddChar.map_zero_eq_one]
  simp [*]

section
variable (A : Eis) (hA : A≠0) (H : Eis)

lemma barePhysicalFourier_outer_one :
    barePhysicalFourier A 1 hA one_ne_zero H = sexticGauss A hA H := by
  unfold barePhysicalFourier
  rw [elementFourier_congr (A*1) A (mul_ne_zero hA one_ne_zero) hA _ H <| mul_one A]
  simp only [sexticGauss_one, mul_one]
  rfl

lemma bareCongruenceCoefficient_outer_one :
    bareCongruenceCoefficient A 1 hA H=sexticGauss A hA H := by
  have he := barePhysicalFourier_eq A 1 hA one_ne_zero H
  rw [barePhysicalFourier_outer_one] at he
  simpa using he.symm

end

theorem bareCongruenceCoefficient_prime_power (p : Eis) (hp : Prime p)
    [(⟮p⟯:EisIdeal).IsMaximal] (hg : goodLambda∉⟮p⟯) (n k j : ℕ) :
    bareCongruenceCoefficient (p^(n+1)) (p^k) (pow_ne_zero _ hp.ne_zero) (p^j) =
      positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) n k j := by
  by_cases hk : k=0
  · subst k
    rw [pow_zero, bareCongruenceCoefficient_outer_one, sexticGauss_prime_power p hp hg,
      positiveScalar_kzero]
  · apply bareCongruenceCoefficient_prime_power_pos <;> assumption

theorem bareCongruenceCoefficient_inner_one (s : Eis) (hs : s≠0) (H : Eis) :
    bareCongruenceCoefficient 1 s one_ne_zero H = outerQuotient s (Ideal.Quotient.mk _ H) := by
  let := finite_quotient_span hs
  let : Fintype <| Eis ⧸ ⟮s⟯ := Fintype.ofFinite _
  have htest (d : Eis ⧸ ⟮s⟯) :
      s∣H-1*representative s d ↔ d=Ideal.Quotient.mk _ H := by
    rw [one_mul, ← Ideal.mem_span_singleton, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem,
      representative_spec, eq_comm]
  have hraw (k : Eis) : rawFourier 1 one_ne_zero (outerQuotient 1) k=1 := by
    rw [rawFourier_outer, sexticGauss_one]
  unfold bareCongruenceCoefficient congruenceCoefficient
  simp_rw [hraw]
  simp only [tsum_fintype]
  rw [Finset.sum_eq_single <| Ideal.Quotient.mk _ H]
  · grind
  · grind
  · simp

end OAI.SevenEighths.ProbePhysical
