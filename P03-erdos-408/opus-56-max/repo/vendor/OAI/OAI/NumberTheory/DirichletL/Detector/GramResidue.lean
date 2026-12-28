module

public import OAI.NumberTheory.DirichletL.Detector.GramPrimeSeparation

public section

namespace OAI.SevenEighths.ProbeGramCommon

open CanonicalQuadraticSieve RayFourExpansion ConcretePrimeRowBridge UniqueFactorizationMonoid

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {ι : Type*} [Fintype ι]

theorem exists_nonexceptional_residue (S) (hS : ∀P∈S,P.IsMaximal) (σ)
    (C k : O) (hC : C≠0) (hk0 : k≠0) (u) (a b) (r : O)
    (hr : Supported (Ideal.span {r})) (hk : k=u.val*goodLambda^a*(2:O)^b*r)
    (P : ι→Id) [∀i,(P i).IsMaximal] (hg : ∀i,goodLambda∉P i) (c)
    (hc : ∀i,1≤c i) (hfac : Ideal.span {C}=∏i,P i^c i)
    (p : Id) [p.IsMaximal] (hp0 : p≠0) (hgp : goodLambda∉p)
    (hchar : ringChar (O⧸p)≠2) (hfixed : ¬p∣jointFixedModulus S hS) (hcommon : ¬p∣∏i,P i)
    (he : ¬6∣(normalizedFactors (Ideal.span {r})).count p) :
    ∃(M : Id)(hM : M≠0),
      Ideal.absNorm M≤Ideal.absNorm (jointFixedModulus S hS)*
        Ideal.absNorm (Ideal.span {C})*Ideal.absNorm (Ideal.span {k}) ∧
      letI : Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient hM
      letI : Fintype (O⧸M):=Fintype.ofFinite _
      ∀d : O,∃A : O⧸M → O⧸M →ℂ,
        (∀n₁ n₂,A (Ideal.Quotient.mk M n₁) (Ideal.Quotient.mk M n₂)=
          jointExtension S hS σ C k u a b r hr P hg c (d*n₁) (d*n₂)) ∧
        (∀x y,‖A x y‖≤Ideal.absNorm (Ideal.span {C})) ∧
        ∑x,∑y,A x y =0 := by
  obtain ⟨J,hJ,hcop,hJ0⟩ := exists_nonexceptional_separation (jointFixedModulus S hS)
    (∏i,P i) (Ideal.span {r}) p hr.1 hp0 hfixed hcommon
  let e := (normalizedFactors (Ideal.span {r})).count p
  let M : Id := jointFixedModulus S hS*(∏i,P i)*J *p^e
  have hMperiod : M=jointPeriod S hS P r := by
    rw [jointPeriod,hJ]
    ring
  have hM0 := hMperiod ▸ show jointPeriod S hS P r≠0 from mul_ne_zero (mul_ne_zero (jointFixedModulus_nonzero S hS) (by
        intro hz
        have hd : ∏i,P i ∣Ideal.span {C} := by
          rw [hfac]
          exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _=>dvd_pow_self _ (Nat.one_le_iff_ne_zero.mp (hc i)))
        rw [hz,zero_dvd_iff] at hd
        exact hC (Ideal.span_singleton_eq_bot.mp hd)))
      (Ideal.span_singleton_eq_bot.not.mpr (CenteredMomentSupportedCorrelation.supported_element_ne_zero r hr))
  refine ⟨M,hM0,?_,?_⟩
  · rw [hMperiod]
    rw [jointPeriod,map_mul,map_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by
        apply Nat.le_of_dvd (Nat.pos_of_ne_zero
          (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hC)))
        apply map_dvd Ideal.absNorm
        rw [hfac]
        exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _=>dvd_pow_self _ (Nat.one_le_iff_ne_zero.mp (hc i)))))
      (by
          apply Nat.le_of_dvd
          · exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hk0))
          · apply map_dvd Ideal.absNorm
            rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd]
            exact ⟨u.val*λ₀^a*2^b,by grind⟩)
  · let : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient hM0
    let : Fintype (O⧸M) := Fintype.ofFinite _
    let : Finite (O⧸jointFixedModulus S hS*(∏i,P i)*J) :=
      Ring.HasFiniteQuotients.finiteQuotient (left_ne_zero_of_mul hM0)
    let : Fintype (O⧸jointFixedModulus S hS*(∏i,P i)*J) := Fintype.ofFinite _
    let : Finite (O⧸p^e) := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero _ hp0)
    let : Fintype (O⧸p^e) := Fintype.ofFinite _
    intro d
    let A : O⧸M → O⧸M →ℂ := fun x y=>
      jointExtension S hS σ C k u a b r hr P hg c (d*x.out) (d*y.out)
    refine ⟨A,?_,?_, show ∑x : O⧸ jointFixedModulus S hS*(∏i,P i)*J *p^e, ∑y : O⧸ jointFixedModulus S hS*(∏i,P i)*J *p^e, jointExtension S hS σ C k u a b r hr P hg c (d*x.out) (d*y.out) =0 by
        have he0 : e≠0 := by omega
        simp_rw [jointExtension_local_factor S hS σ C k u a b r hr P hg c J p hgp e he0 hJ]
        apply joint_mean_of_local_factor _ p hgp hchar e e (Nat.one_le_iff_ne_zero.mpr he0) he hcop
          (fun x y=>jointRemainder S hS σ C k u a b r hr P hg c J (d*x) (d*y)) _ d
        intro x z y hxz
        apply jointRemainder_periodic_first
        rw [←mul_sub]
        exact (jointFixedModulus S hS*(∏i,P i)*J).mul_mem_left d hxz⟩
    · intro n₁ n₂
      apply jointExtension_dilation_periodic
      · rw [←hMperiod]
        exact Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out (Ideal.Quotient.mk M n₁))
      · rw [←hMperiod]
        exact Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out (Ideal.Quotient.mk M n₂))
    · intro x y
      rw [hfac]
      exact jointExtension_norm S hS σ C k u a b r hr P hg c hc _ _
