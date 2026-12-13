module

public import OAI.NumberTheory.DirichletL.Detector.GramJointSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

section
open scoped Classical
open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss RayFourExpansion
open ConcretePrimeRowBridge
variable {ι : Type*} [Fintype ι]

variable (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal) (σ : RayRing) (C k : Eis) (u : Eisˣ) (a b : ℕ)
  (r : Eis) (hr : Supported ⟮r⟯) (P : ι→EisIdeal) [∀i,P i |>.IsMaximal]
  (hg : ∀i,goodLambda∉P i) (c : ι→ℕ)

def jointRemainder (J : EisIdeal) (n₁ n₂ : Eis) : ℂ :=
  jointFixed S hS σ C u a b r hr n₁ n₂*
    (idealRowHom n₁ J*star (idealRowHom n₂ ⟮r⟯))*globalExtension P hg c n₁ n₂ k

theorem jointExtension_local_factor
    (J p : EisIdeal) [p.IsMaximal] (hgp : goodLambda∉p) (e : ℕ) (he : e≠0)
    (hfactor : ⟮r⟯=J*p^e) (n₁ n₂ : Eis) :
    jointExtension S hS σ C k u a b r hr P hg c n₁ n₂=
      (actualSextic p hgp^e) (Ideal.Quotient.mk p n₁)*
        jointRemainder S hS σ C k u a b r hr P hg c J n₁ n₂ := by
  rw [jointExtension,show idealRowHom n₁ ⟮r⟯=
      idealRowHom n₁ J*(actualSextic p hgp^e) (Ideal.Quotient.mk p n₁) by
    rw [hfactor,map_mul,map_pow,idealRowHom_prime n₁ p hgp,MulChar.pow_apply' _ he],jointRemainder]
  ring

lemma jointRemainder_periodic_first
    (J : EisIdeal) (n m y : Eis) (h : n-m∈jointFixedModulus S hS*(∏i,P i)*J) :
    jointRemainder S hS σ C k u a b r hr P hg c J n y=
      jointRemainder S hS σ C k u a b r hr P hg c J m y := by
  have hf := jointFixed_periodic S hS σ C u a b r hr n y m y
    (Ideal.mul_le_left <| Ideal.mul_le_left h) <| by simp
  have hm := idealRowHom_congr_mod J n m <| Ideal.mul_le_right h
  simp only [jointRemainder,hf,hm,globalExtension_periodic P hg c n y m y k k
    (Ideal.mul_le_right <| Ideal.mul_le_left h) (by simp) <| by simp]

theorem jointExtension_mean_zero
    (J p : EisIdeal) [p.IsMaximal] (hgp : goodLambda∉p) (hchar : ringChar (Eis⧸p)≠2)
    (e : ℕ) (he : ¬6∣e) (hfactor : ⟮r⟯=J*p^e)
    (hcop : IsCoprime (jointFixedModulus S hS*(∏i,P i)*J) <| p^e)
    [Fintype <| Eis⧸jointFixedModulus S hS*(∏i,P i)*J] [Fintype <| Eis⧸p^e]
    [Fintype <| Eis⧸jointFixedModulus S hS*(∏i,P i)*J*p^e] (d : Eis) :
    (∑x : Eis⧸jointFixedModulus S hS*(∏i,P i)*J*p^e,
      ∑y : Eis⧸jointFixedModulus S hS*(∏i,P i)*J*p^e,
        jointExtension S hS σ C k u a b r hr P hg c (d*x.out) (d*y.out))=0 := by
  have he0 : e≠0 := fun h => he <| h ▸ dvd_zero 6
  have he1 := Nat.one_le_iff_ne_zero.mpr he0
  simp_rw [jointExtension_local_factor S hS σ C k u a b r hr P hg c J p hgp e he0 hfactor]
  apply joint_mean_of_local_factor _ p hgp hchar e e he1 he hcop
    (fun x y=>jointRemainder S hS σ C k u a b r hr P hg c J (d*x) <| d*y) _ d
  intro x z y hxz
  apply jointRemainder_periodic_first
  rw [←mul_sub]
  exact (jointFixedModulus S hS*(∏i,P i)*J).mul_mem_left d hxz

end

section
open scoped Classical
variable {ι : Type*} [Fintype ι]

lemma common_radical_norm_le (C : Eis) (hC : C≠0) (P : ι→EisIdeal) (c : ι→ℕ)
    (hc : ∀i,1≤c i) (he : ⟮C⟯=∏i,P i^c i) :
    Ideal.absNorm (∏i,P i)≤Ideal.absNorm ⟮C⟯ := by
  apply Nat.le_of_dvd <| Nat.pos_of_ne_zero
    <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hC
  apply map_dvd Ideal.absNorm
  rw [he]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _=>dvd_pow_self _ <| Nat.one_le_iff_ne_zero.mp <| hc i

variable (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)

lemma jointPeriod_norm_bound
    (C k : Eis) (hC : C≠0) (hk0 : k≠0) (u : Eisˣ) (a b : ℕ) (r : Eis)
    (hk : k=u.val*λ₀^a*(2:Eis)^b*r) (P : ι→EisIdeal) (c : ι→ℕ)
    (hc : ∀i,1≤c i) (he : ⟮C⟯=∏i,P i^c i) :
    Ideal.absNorm (jointPeriod S hS P r)≤
      Ideal.absNorm (jointFixedModulus S hS)*Ideal.absNorm ⟮C⟯*Ideal.absNorm ⟮k⟯ := by
  rw [jointPeriod,map_mul,map_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ <| common_radical_norm_le C hC P c hc he)
    <| numerator_good_norm_le u a b r k hk hk0

lemma jointPeriod_nonzero (C : Eis) (hC : C≠0) (P : ι→EisIdeal) (c : ι→ℕ)
    (hc : ∀i,1≤c i) (he : ⟮C⟯=∏i,P i^c i) (r : Eis) (hr : r≠0) :
    jointPeriod S hS P r≠0 := by
  exact mul_ne_zero (mul_ne_zero (jointFixedModulus_nonzero S hS) <| by
    intro hz
    have hd : (∏i,P i)∣⟮C⟯ := by
      rw [he]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun i _=>dvd_pow_self _ <| Nat.one_le_iff_ne_zero.mp <| hc i
    rw [hz,zero_dvd_iff] at hd
    exact hC <| Ideal.span_singleton_eq_bot.mp hd)
    <| Ideal.span_singleton_eq_bot.not.mpr hr

end

section
open scoped Classical
open UniqueFactorizationMonoid

lemma maximal_coprime_of_not_dvd (p J : EisIdeal) [p.IsMaximal] (h : ¬p∣J) : IsCoprime J p := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra htop
  apply h
  apply Ideal.dvd_iff_le.mpr
  rw [Ideal.IsMaximal.eq_of_le inferInstance htop le_sup_right]
  exact le_sup_left

theorem exists_prime_separation (I p : EisIdeal) (hI : I≠0) [p.IsMaximal] (hp0 : p≠0) :
    ∃J : EisIdeal,I=J*p^((normalizedFactors I).count p) ∧ IsCoprime J p ∧ J≠0 := by
  have hp := Ideal.prime_of_isPrime hp0 inferInstance
  obtain ⟨J,hJ,hnd⟩ := (FiniteMultiplicity.of_prime_left hp hI).exists_eq_pow_mul_and_not_dvd
  have he : multiplicity p I=(normalizedFactors I).count p := by
    simpa only [normalize_eq] using multiplicity_eq_count_normalizedFactors hp.irreducible hI
  refine ⟨J,?_,maximal_coprime_of_not_dvd p J hnd,?_⟩
  · rw [←he,mul_comm]
    exact hJ
  grind

theorem exists_nonexceptional_separation (L R I p : EisIdeal) (hI : I≠0)
    [p.IsMaximal] (hp0 : p≠0) (hL : ¬p∣L) (hR : ¬p∣R) :
    ∃J : EisIdeal,I=J*p^((normalizedFactors I).count p) ∧
      IsCoprime (L*R*J) (p^((normalizedFactors I).count p)) ∧ J≠0 := by
  obtain ⟨J,hJ,hcop,hJ0⟩ := exists_prime_separation I p hI hp0
  exact ⟨J,hJ,((maximal_coprime_of_not_dvd p L hL).mul_left
    <| maximal_coprime_of_not_dvd p R hR).mul_left hcop |>.pow_right,hJ0⟩

end
open scoped Classical
open CanonicalQuadraticSieve RayFourExpansion ConcretePrimeRowBridge UniqueFactorizationMonoid
variable {ι : Type*} [Fintype ι]

theorem exists_nonexceptional_residue (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal) (σ : RayRing)
    (C k : Eis) (hC : C≠0) (hk0 : k≠0) (u : Eisˣ) (a b : ℕ) (r : Eis)
    (hr : Supported ⟮r⟯) (hk : k=u.val*goodLambda^a*(2:Eis)^b*r)
    (P : ι→EisIdeal) [∀i,P i |>.IsMaximal] (hg : ∀i,goodLambda∉P i) (c : ι→ℕ)
    (hc : ∀i,1≤c i) (hfac : ⟮C⟯=∏i,P i^c i)
    (p : EisIdeal) [p.IsMaximal] (hp0 : p≠0) (hgp : goodLambda∉p)
    (hchar : ringChar (Eis⧸p)≠2) (hfixed : ¬p∣jointFixedModulus S hS) (hcommon : ¬p∣∏i,P i)
    (he : ¬6∣(normalizedFactors ⟮r⟯).count p) :
    ∃(M : EisIdeal)(hM : M≠0),
      Ideal.absNorm M≤Ideal.absNorm (jointFixedModulus S hS)*
        Ideal.absNorm ⟮C⟯*Ideal.absNorm ⟮k⟯ ∧
      letI : Finite <| Eis⧸M:=Ring.HasFiniteQuotients.finiteQuotient hM
      letI : Fintype <| Eis⧸M:=Fintype.ofFinite _
      ∀d : Eis,∃A : Eis⧸M→Eis⧸M→ℂ,
        (∀n₁ n₂,A (Ideal.Quotient.mk M n₁) (Ideal.Quotient.mk M n₂)=
          jointExtension S hS σ C k u a b r hr P hg c (d*n₁) (d*n₂)) ∧
        (∀x y,‖A x y‖≤Ideal.absNorm ⟮C⟯) ∧
        (∑x,∑y,A x y)=0 := by
  obtain ⟨J,hJ,hcop,hJ0⟩ := exists_nonexceptional_separation (jointFixedModulus S hS)
    (∏i,P i) ⟮r⟯ p hr.1 hp0 hfixed hcommon
  let e := normalizedFactors ⟮r⟯ |>.count p
  let M := jointFixedModulus S hS*(∏i,P i)*J*p^e
  have hMperiod : M=jointPeriod S hS P r := by
    rw [jointPeriod,hJ]
    dsimp [M,e]
    ring
  have hM0 := hMperiod ▸ jointPeriod_nonzero S hS C hC P c hc hfac r
    (CenteredMomentSupportedCorrelation.supported_element_ne_zero r hr)
  refine ⟨M,hM0,?_,?_⟩
  · rw [hMperiod]
    apply jointPeriod_norm_bound <;> assumption
  · let := Ring.HasFiniteQuotients.finiteQuotient hM0
    let : Fintype <| Eis⧸M := Fintype.ofFinite _
    let :=
      Ring.HasFiniteQuotients.finiteQuotient <| left_ne_zero_of_mul hM0
    let : Fintype <| Eis⧸jointFixedModulus S hS*(∏i,P i)*J := Fintype.ofFinite _
    let : Finite <| Eis⧸p^e := Ring.HasFiniteQuotients.finiteQuotient <| pow_ne_zero _ hp0
    let : Fintype <| Eis⧸p^e := Fintype.ofFinite _
    intro d
    let A : Eis⧸M→Eis⧸M→ℂ := fun x y=>
      jointExtension S hS σ C k u a b r hr P hg c (d*x.out) <| d*y.out
    refine ⟨A,?_,?_,?_⟩
    · intro n₁ n₂
      apply jointExtension_dilation_periodic
      · rw [←hMperiod]
        exact Ideal.Quotient.eq.mp <| Ideal.Quotient.mk_out <| Ideal.Quotient.mk M n₁
      · rw [←hMperiod]
        exact Ideal.Quotient.eq.mp <| Ideal.Quotient.mk_out <| Ideal.Quotient.mk M n₂
    · intro x y
      rw [hfac]
      apply jointExtension_norm <;> assumption
    · exact jointExtension_mean_zero S hS σ C k u a b r hr P hg c J p hgp hchar e he hJ hcop d

end OAI.SevenEighths.ProbeGramCommon
