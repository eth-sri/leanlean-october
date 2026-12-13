module

public import OAI.NumberTheory.DirichletL.Moments.PrimePool
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationFamily

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentPrimeElements
open scoped Classical
open CanonicalQuadraticSieve CompletedGauss CenteredMomentPrimePool

def elementPool (P : EisIdeals) : Finset Eis := P.image primaryPrime

theorem primaryPrime_data (P : EisIdeal) (hp : Prime P) (hbad : P ∉ fixedBadPrimes) :
    Prime (primaryPrime P) ∧ ⟮primaryPrime P⟯ = P ∧
    ConcretePrimeRowBridge.goodLambda^2 ∣ primaryPrime P - 1 ∧
    Supported ⟮primaryPrime P⟯ ∧
    ConcretePrimeRowBridge.goodLambda ∉ ⟮primaryPrime P⟯ ∧
    ringChar (Eis ⧸ ⟮primaryPrime P⟯) ≠ 2 := by
  let := Ideal.isPrime_of_prime hp |>.isMaximal hp.ne_zero
  have hg := prime_good_iff_not_bad P |>.mpr hbad
  have hn := primaryPrime_ne_zero P hg.1
  have hs := primaryPrime_spec P hn |>.2.2
  have hsupport : Supported P := by
    refine ⟨hp.ne_zero,?_⟩
    intro Q hQ
    have he : Q = P := by
      simpa only [UniqueFactorizationMonoid.normalizedFactors_irreducible hp.irreducible,
        normalize_eq,Multiset.mem_singleton] using hQ
    subst Q
    exact hg
  refine ⟨?_,hs.1,hs.2,?_,?_,?_⟩
  · apply Ideal.span_singleton_prime hn |>.mp
    rw [hs.1]
    infer_instance
  · rwa [hs.1]
  · rw [hs.1]
    exact hg.1
  · grind

section
variable (P : EisIdeals) (hp : ∀ Q ∈ P, Prime Q) (hbad : ∀ Q ∈ P, Q ∉ fixedBadPrimes)
include hp hbad

theorem elementPool_card :
    (elementPool P).card = P.card := by
  apply Finset.card_image_of_injOn
  intro Q hQ R hR he
  rw [← primaryPrime_data Q (hp Q hQ) (hbad Q hQ) |>.2.1,
    ← primaryPrime_data R (hp R hR) (hbad R hR) |>.2.1,he]

theorem elementPool_data (p : Eis) (hpm : p ∈ elementPool P) :
    Prime p ∧ ⟮p⟯ ∈ P ∧
    ConcretePrimeRowBridge.goodLambda^2 ∣ p-1 ∧
    Supported ⟮p⟯ ∧
    ConcretePrimeRowBridge.goodLambda ∉ ⟮p⟯ ∧
    ringChar (Eis ⧸ ⟮p⟯) ≠ 2 := by
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hpm
  obtain ⟨hpr,hspan,hprim,hs,hg,hc⟩ := primaryPrime_data Q (hp Q hQ) <| hbad Q hQ
  grind

end

theorem primePool_data (M : EisIdeal) [NeZero M] (H : Subgroup (Eis ⧸ M)ˣ)
    (S : EisIdeals) (hS : fixedBadPrimes ⊆ S) (a b x : ℝ)
    (Q : EisIdeal) (hQ : Q ∈ primePool M H S a b x) :
    Prime Q ∧ Q ∉ fixedBadPrimes := by
  obtain ⟨hQ,hQS⟩ := Finset.mem_sdiff.mp hQ
  exact ⟨PNT.AnnularPrimeMass.mem_annularPrimeIdeals _ _ _ _ _ |>.mp hQ |>.2.1,
    fun hbad => hQS <| hS hbad⟩

variable (P : EisIdeals) (hp : ∀ Q ∈ P, Prime Q) (hbad : ∀ Q ∈ P, Q ∉ fixedBadPrimes)
  (R : EisIdeal)
include hp hbad

theorem elementPool_eligible :
    (elementPool P).filter (¬⟮·⟯ ∣ R) =
      elementPool (eligiblePool P R) := by
  ext p
  simp only [elementPool,eligiblePool,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨Q,hQ,rfl⟩,hnot⟩
    refine ⟨Q,⟨hQ,?_⟩,rfl⟩
    rwa [← primaryPrime_data Q (hp Q hQ) (hbad Q hQ) |>.2.1]
  · rintro ⟨Q,⟨hQ,hnot⟩,rfl⟩
    refine ⟨⟨Q,hQ,rfl⟩,?_⟩
    rwa [primaryPrime_data Q (hp Q hQ) (hbad Q hQ) |>.2.1]

theorem eligible_element_card_half (hR : R ≠ 0) (Z ell B : ℝ) (hZ : 1 < Z) (hell : 0 < ell)
    (hlower : ∀ Q ∈ P, Z^ell ≤ 𝒩 Q)
    (hupper : 𝒩 R ≤ Z^B) (hsize : 2*(B/ell) ≤ P.card) :
    (P.card : ℝ)/2 ≤ (elementPool P |>.filter (¬⟮·⟯ ∣ R)).card := by
  rw [elementPool_eligible P hp hbad R,elementPool_card (eligiblePool P R)
    (fun Q hQ => hp Q (Finset.mem_filter.mp hQ).1)
    fun Q hQ => hbad Q (Finset.mem_filter.mp hQ).1]
  apply eligiblePool_half <;> assumption

end OAI.SevenEighths.CenteredMomentPrimeElements

namespace OAI.SevenEighths.CenteredMomentAmplificationEnergy
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentGaussEnergy CenteredMomentAmplificationGlobal
open CenteredMomentAmplificationCount

def eligiblePairs (rows P : Finset Eis) (allow : Eis → Eis → Prop) : Finset (Eis × Eis) :=
  rows.product P |>.filter fun x => allow x.1 x.2

section
variable (x : Eis × Eis)

def outputRow : Eis := x.2^6*x.1

theorem outputRow_norm (Z M L : ℝ) (hZ : 0 < Z)
    (hh : 𝒩 ⟮x.1⟯ ≤ Z^M)
    (hp : 𝒩 ⟮x.2⟯ ≤ Z^L) :
    𝒩 ⟮outputRow x⟯ ≤ Z^(M+6*L) := by
  calc
    _ ≤ (Z^L)^6 * Z^M :=
      le_of_eq_of_le (by
      simp only [outputRow,← Ideal.span_singleton_mul_span_singleton,
        ← Ideal.span_singleton_pow,map_mul,map_pow,Nat.cast_mul,Nat.cast_pow]) <| mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hp 6) hh
      (Nat.cast_nonneg _) <| by positivity
    _ = _ := by
      rw [← Real.rpow_mul_natCast hZ.le,← Real.rpow_add hZ]
      congr 1
      ring

end

section
variable (rows P : Finset Eis) (allow : Eis → Eis → Prop)

theorem amplified_energy_pushforward
    (hrows : ∀ h ∈ rows, h ≠ 0) (hp : ∀ p ∈ P, Prime p)
    (hprimary : ∀ p ∈ P, ConcretePrimeRowBridge.goodLambda^2 ∣ p-1)
    (Z ell M L : ℝ) (hZ : 1 < Z) (hell : 0 < ell)
    (hpl : ∀ p ∈ P, Z^ell ≤ 𝒩 ⟮p⟯)
    (hpu : ∀ p ∈ P, 𝒩 ⟮p⟯ ≤ Z^L)
    (hhu : ∀ h ∈ rows, 𝒩 ⟮h⟯ ≤ Z^M)
    (H : Eis → ℂ) :
    (∑ x ∈ eligiblePairs rows P allow, ‖H <| outputRow x‖^2) ≤
      (M+6*L)/ell*∑ y ∈ eligiblePairs rows P allow |>.image outputRow, ‖H y‖^2 := by
  apply positive_pushforward_bound _ outputRow (‖H ·‖^2) _ fun _ _ => sq_nonneg _
  intro y hy
  obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp hy
  have hxm := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
  have hy0 : y ≠ 0 := by
    rw [← hxy]
    exact mul_ne_zero (pow_ne_zero _ (hp x.2 hxm.2).ne_zero) <| hrows x.1 hxm.1
  apply amplified_row_fiber_count _ y hy0
  · intro z hz
    exact hp z.2 (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).2
  · intro z hz
    exact hprimary z.2 (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).2
  · intro z hz
    exact Finset.mem_filter.mp hz |>.2
  · exact hZ
  · exact hell
  · intro z hz
    exact hpl z.2 (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).2
  · rw [← hxy]
    exact outputRow_norm x Z M L (zero_lt_one.trans hZ) (hhu x.1 hxm.1) <| hpu x.2 hxm.2

theorem sum_eligiblePairs (f : Eis → Eis → ℝ) :
    (∑ h ∈ rows, ∑ p ∈ P.filter <| allow h, f h p) =
      ∑ x ∈ eligiblePairs rows P allow, f x.1 x.2 := by
  simp only [eligiblePairs,Finset.sum_filter]
  exact Finset.sum_product rows P (fun x => if allow x.1 x.2 then f x.1 x.2 else 0) |>.symm

end

variable {α : Type*} (S : Finset α) (a : α → Eis) (ha : ∀ i, Supported ⟮a i⟯)
  (c : α → ℂ)

def errorEnergy (h p : Eis) : ℝ :=
  ‖amplificationError S a ha c (fun i => multiplicity p <| a i) p 1 h‖^2 +
  ‖amplificationError S a ha c (fun i => multiplicity p <| a i) p 6 h‖^2 +
  ‖amplificationError S a ha c (fun i => multiplicity p <| a i) p 7 h‖^2

theorem gauss_energy_amplification (rows P : Finset Eis) (allow : Eis → Eis → Prop)
    (hrows : ∀ h ∈ rows, h ≠ 0) (hp : ∀ p ∈ P, Prime p)
    (hs : ∀ p ∈ P, Supported ⟮p⟯)
    (hg : ∀ p ∈ P, ConcretePrimeRowBridge.goodLambda ∉ ⟮p⟯)
    (hc : ∀ p ∈ P, ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
    (hprimary : ∀ p ∈ P, ConcretePrimeRowBridge.goodLambda^2 ∣ p-1)
    (hallow : ∀ h ∈ rows, ∀ p ∈ P, allow h p → ¬p ∣ h)
    (κ : ℝ) (hκ : 0 < κ) (hsize : ∀ h ∈ rows, κ ≤ (P.filter <| allow h).card)
    (Z ell M L : ℝ) (hZ : 1 < Z) (hell : 0 < ell)
    (hpl : ∀ p ∈ P, Z^ell ≤ 𝒩 ⟮p⟯)
    (hpu : ∀ p ∈ P, 𝒩 ⟮p⟯ ≤ Z^L)
    (hhu : ∀ h ∈ rows, 𝒩 ⟮h⟯ ≤ Z^M) :
    (∑ h ∈ rows, ‖gaussPolynomial S a ha c h‖^2) ≤ 4/κ*
      ((M+6*L)/ell*(∑ y ∈ eligiblePairs rows P allow |>.image outputRow,
        ‖gaussPolynomial S a ha c y‖^2) +
        ∑ x ∈ eligiblePairs rows P allow, errorEnergy S a ha c x.1 x.2) := by
  have hj : (∑ h ∈ rows, ‖gaussPolynomial S a ha c h‖^2) ≤
      4/κ*∑ x ∈ eligiblePairs rows P allow,
        (‖gaussPolynomial S a ha c <| outputRow x‖^2 + errorEnergy S a ha c x.1 x.2) := by
    change _ ≤ 4/κ*∑ x ∈ eligiblePairs rows P allow,
      (‖gaussPolynomial S a ha c <| x.2^6*x.1‖^2 + errorEnergy S a ha c x.1 x.2)
    rw [← sum_eligiblePairs rows P allow fun h p =>
      ‖gaussPolynomial S a ha c <| p^6*h‖^2 + errorEnergy S a ha c h p,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h hh
    have hb := polynomial_pool_bound S a ha c (P.filter <| allow h) (Finset.card_pos.mp <| Nat.cast_pos.mp <| hκ.trans_le <| hsize h hh)
      (fun p hpP => hp p (Finset.mem_filter.mp hpP).1)
      (fun p hpP => hs p (Finset.mem_filter.mp hpP).1)
      (fun p hpP => hg p (Finset.mem_filter.mp hpP).1)
      (fun p hpP => hc p (Finset.mem_filter.mp hpP).1) h
      fun p hpP => hallow h hh p (Finset.mem_filter.mp hpP).1 (Finset.mem_filter.mp hpP).2
    exact le_trans (by
        simpa only [errorEnergy,add_assoc] using hb)
      <| mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hκ <| hsize h hh)
        <| Finset.sum_nonneg fun p _ => add_nonneg (sq_nonneg _) <| by unfold errorEnergy; positivity
  have hf := amplified_energy_pushforward rows P allow hrows hp hprimary Z ell M L hZ hell
    hpl hpu hhu <| gaussPolynomial S a ha c
  apply hj.trans
  apply mul_le_mul_of_nonneg_left _ <| by positivity
  rw [Finset.sum_add_distrib]
  exact add_le_add hf le_rfl

end OAI.SevenEighths.CenteredMomentAmplificationEnergy

namespace OAI.SevenEighths.CenteredMomentAmplificationShortening
open scoped Classical
open CanonicalQuadraticSieve CanonicalRowCompletion ConcretePrimeRowBridge
open CenteredMomentGaussEnergy CenteredMomentSupportedCorrelation CenteredMomentUnequal
open CenteredMomentAmplification CenteredMomentAmplificationLocal ProbePhysical

def residualCharacter (p : Eis) (k : ℕ) (u : Eis) : ℂ :=
  sexticReciprocityPhase p u ^ k * idealRowHom u ⟮p⟯ ^ (2*k)

section
variable (p u : Eis) (k : ℕ) (hp : Supported ⟮p⟯) (hu : Supported ⟮u⟯)
  (hpp : goodLambda^2 ∣ p-1) (hup : goodLambda^2 ∣ u-1)
include hp hu hpp hup

theorem crossFactor_primary :
    idealRowHom u ⟮p^k⟯ * idealRowHom (p^k) ⟮u⟯ =
      residualCharacter p k u := by
  rw [← Ideal.span_singleton_pow,map_pow,idealRowHom_argument_pow p k _ hu,
    idealRowHom_primary_reciprocity u p hup hpp hu hp,
    sexticReciprocityPhase_symm u p,mul_pow]
  unfold residualCharacter
  ring

theorem gauss_primary_power_product (hcop : IsCoprime p u) (h : Eis) :
    sexticGauss (p^k*u) (mul_ne_zero (pow_ne_zero _ <| supportedElement_ne_zero p hp)
      <| supportedElement_ne_zero u hu) h =
      residualCharacter p k u * sexticGauss (p^k) (pow_ne_zero _ <| supportedElement_ne_zero p hp) h *
        sexticGauss u (supportedElement_ne_zero u hu) h := by
  rw [sexticGauss_coprime_product (p^k) u (supported_power p hp k) hu hcop.pow_left,
    crossFactor_primary p u k hp hu hpp hup]

end

section
variable (p : Eis) (k : ℕ)

def primeRoot : ℂ :=
  (Real.sqrt <| 𝒩 ⟮p⟯^k : ℂ)

theorem primeRoot_sq :
    primeRoot p k * primeRoot p k = (Ideal.absNorm ⟮p⟯ : ℂ)^k := by
  rw [primeRoot,← Complex.ofReal_mul,Real.mul_self_sqrt <| by positivity,Complex.ofReal_pow,
    Complex.ofReal_natCast]

end

section
variable (p u : Eis)

theorem modulusRoot_product (k : ℕ) :
    (Real.sqrt 𝒩 ⟮p^k*u⟯ : ℂ) =
      primeRoot p k * (Real.sqrt 𝒩 ⟮u⟯ : ℂ) := by
  simp only [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_pow,
    map_mul,map_pow,Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (by positivity :
      0 ≤ 𝒩 ⟮p⟯^k),Complex.ofReal_mul,primeRoot]

section
variable (k : ℕ) (n : ℕ) (hp : Supported ⟮p⟯) (hu : Supported ⟮u⟯)
  (hpp : goodLambda^2 ∣ p-1) (hup : goodLambda^2 ∣ u-1) (hcop : IsCoprime p u) (h : Eis)
include hpp hup hcop

theorem gaussRow_shortening :
    gaussRow (p^k*u) (supported_mul_elements _ _ (supported_power p hp k) hu) h =
      residualCharacter p k u *
        (sexticGauss (p^k) (pow_ne_zero _ <| supportedElement_ne_zero p hp) h / primeRoot p k) *
          gaussRow u hu h := by
  unfold gaussRow
  rw [gauss_primary_power_product p u k hp hu hpp hup hcop h,modulusRoot_product]
  ring

theorem central_error_shortening :
    (gaussRow (p^(n+1)*u) (supported_mul_elements _ _ (supported_power p hp <| n+1) hu) h -
      gaussRow (p^(n+1)*u) (supported_mul_elements _ _ (supported_power p hp <| n+1) hu) (p^6*h)) /
        primeRoot p (n+1) =
      (centralLocal p (supportedElement_ne_zero p hp) n h -
        centralLocal p (supportedElement_ne_zero p hp) n (p^6*h)) *
          (residualCharacter p (n+1) u * gaussRow u hu h) := by
  rw [gaussRow_shortening p u (n+1) hp hu hpp hup hcop,
    gaussRow_shortening p u (n+1) hp hu hpp hup hcop]
  rw [show gaussRow u hu (p^6*h) = gaussRow u hu h by
    unfold gaussRow
    rw [gauss_sixth_frequency u hu p h hcop]]
  unfold centralLocal
  rw [← primeRoot_sq p <| n+1]
  ring

end

variable (k : ℕ) (hp : Supported ⟮p⟯) (hu : Supported ⟮u⟯)
include hp hu

theorem supported_phase_sq : sexticReciprocityPhase p u ^ 2 = 1 := by
  unfold sexticReciprocityPhase
  exact_mod_cast QuadraticAllOddCRT.quadraticRaySign_sq _ _
    (supported_residue_odd p hp) <| supported_residue_odd u hu

theorem residualCharacter_moving
    (hpp : goodLambda^2 ∣ p-1) (hup : goodLambda^2 ∣ u-1) :
    residualCharacter p k u = sexticReciprocityPhase p u ^ k *
      idealRowHom (p^(2*k)) ⟮u⟯ := by
  rw [residualCharacter,idealRowHom_argument_pow p (2*k) _ hu,
    idealRowHom_primary_reciprocity p u hpp hup hp hu,mul_pow,
    pow_mul,supported_phase_sq p u hp hu,one_pow,one_mul]

end

variable (p : Eis)

def errorScalar (hp : p ≠ 0) (n : ℕ) (h : Eis) : ℂ :=
  centralLocal p hp n h - centralLocal p hp n (p^6*h)

variable (hp : Prime p) [⟮p⟯.IsMaximal] (hs : Supported ⟮p⟯)
  (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
include hs hg hc

theorem centralLocal_unit_zero (n : ℕ) (hn : n ≠ 0)
    (h : Eis) (hph : ¬p ∣ h) : centralLocal p hp.ne_zero n h = 0 := by
  unfold centralLocal
  rw [← mul_one h,sexticGauss_unit_scale _ (supported_power p hs <| n+1) h 1
    ((hp.irreducible.coprime_iff_not_dvd.mpr hph).symm.pow_right),
    gauss_prime_power_one p hp hg hc]
  simp [*]

theorem centralLocal_six_zero (n : ℕ) (hn5 : n ≠ 5) (hn6 : n ≠ 6)
    (h : Eis) (hph : ¬p ∣ h) : centralLocal p hp.ne_zero n (p^6*h) = 0 := by
  unfold centralLocal
  rw [mul_comm (p^6) h,sexticGauss_unit_scale _ (supported_power p hs <| n+1) h (p^6)
    ((hp.irreducible.coprime_iff_not_dvd.mpr hph).symm.pow_right),
    gauss_prime_power_six p hp hg hc]
  simp [*]

theorem errorScalar_norms (h : Eis) (hph : ¬p ∣ h) :
    ‖errorScalar p hp.ne_zero 0 h‖^2 = (Ideal.absNorm <| Ideal.span {p} : ℝ)⁻¹ ∧
    ‖errorScalar p hp.ne_zero 5 h‖^2 = (1-(Ideal.absNorm <| Ideal.span {p} : ℝ)⁻¹)^2 ∧
    ‖errorScalar p hp.ne_zero 6 h‖^2 = (Ideal.absNorm <| Ideal.span {p} : ℝ)⁻¹ := by
  unfold errorScalar
  rw [centralLocal_six_zero p hp hs hg hc 0 (by decide) (by decide) h hph,
    centralLocal_unit_zero p hp hs hg hc 5 (by decide) h hph,
    centralLocal_unit_zero p hp hs hg hc 6 (by decide) h hph,
    sub_zero,zero_sub,zero_sub,norm_neg,norm_neg,mul_comm (p^6) h]
  exact ⟨centralLocal_one_norm_sq p hp hs hg hc h hph,
    centralLocal_six_norm_sq p hp hs hg hc h hph,
    centralLocal_seven_norm_sq p hp hs hg hc h hph⟩

end OAI.SevenEighths.CenteredMomentAmplificationShortening

namespace OAI.SevenEighths.CenteredMomentAmplificationAllocation
open scoped Classical
open CanonicalQuadraticSieve ConcretePrimeRowBridge CompletedGauss
open CenteredMomentAmplificationGlobal CenteredMomentSupportedCorrelation

theorem primaryGenerator_power (I : EisIdeal) (n : ℕ) :
    primaryGenerator (I^n) = primaryGenerator I ^ n := map_pow primaryGeneratorHom I n

theorem primeRemainder_primary (p : Eis) (hp : Prime p) (hpp : goodLambda^2 ∣ p-1)
    (a : Eis) (ha : Supported ⟮a⟯) (hpa : goodLambda^2 ∣ a-1) :
    goodLambda^2 ∣ primeRemainder p hp a (supported_element_ne_zero a ha)-1 := by
  let r := primeRemainder p hp a <| supported_element_ne_zero a ha
  have hgen := supported_primaryGenerator_ne_zero ⟮r⟯ <| primeRemainder_supported p hp a ha
  have hre : r = primaryGenerator ⟮r⟯ := by
    apply mul_left_cancel₀ <| pow_ne_zero (multiplicity p a) hp.ne_zero
    exact primeRemainder_spec p hp a (supported_element_ne_zero a ha) |>.1.symm.trans <| by
      calc
        a = primaryGenerator ⟮a⟯ := primaryGenerator_span a
          (supported_element_ne_zero a ha) hpa |>.symm
        _ = _ := by
          conv_lhs => rw [primeRemainder_spec p hp a (supported_element_ne_zero a ha) |>.1]
          rw [← Ideal.span_singleton_mul_span_singleton,primaryGenerator_mul,
            ← Ideal.span_singleton_pow,primaryGenerator_power,primaryGenerator_span p hp.ne_zero hpp]
  change goodLambda^2 ∣ r-1
  rw [hre]
  exact primaryGenerator_spec _ hgen |>.2

end OAI.SevenEighths.CenteredMomentAmplificationAllocation

namespace OAI.SevenEighths.CenteredMomentAmplificationRectangle
open scoped Classical
open CenteredMomentAmplificationShortening

theorem centralRoot_extract (p : Eis) (hp : p ≠ 0) (k : ℕ) (T : ℝ) (hT : 0 < T) :
    (Real.sqrt T : ℂ)⁻¹ = (primeRoot p k)⁻¹ *
      (Real.sqrt <| T / 𝒩 ⟮p⟯^k : ℂ)⁻¹ := by
  have hN : 0 < 𝒩 ⟮p⟯ := Nat.cast_pos.mpr
    <| Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr hp
  rw [show Real.sqrt T = Real.sqrt (𝒩 ⟮p⟯^k) *
      Real.sqrt (T / 𝒩 ⟮p⟯^k) by
    rw [← Real.sqrt_mul <| pow_nonneg hN.le k]
    congr 1
    field_simp,Complex.ofReal_mul,mul_inv,primeRoot]

end OAI.SevenEighths.CenteredMomentAmplificationRectangle

namespace OAI.SevenEighths.CenteredMomentAmplificationEligibility
open scoped Classical
open CenteredMomentPrimeElements CenteredMomentAmplificationEnergy CanonicalQuadraticSieve

section
variable (R s : EisIdeal)

def exclusionIdeal (h : Eis) : EisIdeal := R*s*⟮h⟯
def eligible (h p : Eis) : Prop := ¬⟮p⟯∣exclusionIdeal R s h

theorem exclusionIdeal_ne_zero (h : Eis)
    (hR : R ≠ 0) (hs : s ≠ 0) (hh : h ≠ 0) : exclusionIdeal R s h ≠ 0 :=
  mul_ne_zero (mul_ne_zero hR hs) <| Ideal.span_singleton_eq_bot.not.mpr hh

theorem exclusionIdeal_norm (h : Eis) (Z B b M : ℝ) (hZ : 0 < Z)
    (hR : 𝒩 R ≤ Z^B) (hs : 𝒩 s ≤ Z^b)
    (hh : 𝒩 ⟮h⟯ ≤ Z^M) :
    𝒩 (exclusionIdeal R s h) ≤ Z^(B+b+M) := by
  simp only [exclusionIdeal,map_mul,Nat.cast_mul]
  exact le_of_le_of_eq (mul_le_mul
      (mul_le_mul hR hs (Nat.cast_nonneg _) <| Real.rpow_nonneg hZ.le _) hh
      (Nat.cast_nonneg _) <| by positivity) <| by rw [← Real.rpow_add hZ,← Real.rpow_add hZ]

theorem eligible_not_dvd_row (h p : Eis) (he : eligible R s h p) : ¬p∣h := by
  intro hd
  apply he
  exact Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr hd) |>.trans
    <| dvd_mul_left ⟮h⟯ <| R*s

theorem eligible_coprime_divisor (h p : Eis)
    (hp : Prime ⟮p⟯) (he : eligible R s h p) : IsCoprime s ⟮p⟯ := by
  apply HeckeInverseAmplification.prime_coprime_iff ⟨⟮p⟯,hp⟩ s |>.mpr
  intro hd
  exact he <| hd.trans <| dvd_mul_left s R |>.mul_right ⟮h⟯

end

variable {α : Type*} (S : Finset α) (a : α → Eis) (ha : ∀ i, Supported ⟮a i⟯)
  (c : α → ℂ) (rows : Finset Eis) (hrows : ∀ h ∈ rows,h ≠ 0) (P : EisIdeals)
  (hp : ∀ Q ∈ P, Prime Q) (hbad : ∀ Q ∈ P,Q ∉ fixedBadPrimes) (hP : P.Nonempty) (R s : EisIdeal)
  (hR0 : R ≠ 0) (hs0 : s ≠ 0)
include hp hbad hR0 hs0

theorem uniform_eligible_pool (Z ell B b M : ℝ) (hZ : 1 < Z) (hell : 0 < ell)
    (hlower : ∀ Q ∈ P,Z^ell ≤ 𝒩 Q)
    (hR : 𝒩 R ≤ Z^B) (hs : 𝒩 s ≤ Z^b)
    (hsize : 2*((B+b+M)/ell) ≤ P.card)
    (h : Eis) (hh0 : h ≠ 0) (hh : 𝒩 ⟮h⟯ ≤ Z^M) :
    (P.card:ℝ)/2 ≤ (elementPool P |>.filter <| eligible R s h).card := by
  unfold eligible
  convert eligible_element_card_half P hp hbad (exclusionIdeal R s h)
    (exclusionIdeal_ne_zero R s h hR0 hs0 hh0) Z ell (B+b+M) hZ hell hlower
    (exclusionIdeal_norm R s h Z B b M (zero_lt_one.trans hZ) hR hs hh) hsize

include hrows hP in
theorem actual_eligible_amplification
    (Z ell B b M L : ℝ) (hZ : 1 < Z) (hell : 0 < ell)
    (hlower : ∀ Q ∈ P,Z^ell ≤ 𝒩 Q)
    (hupper : ∀ Q ∈ P,𝒩 Q ≤ Z^L)
    (hR : 𝒩 R ≤ Z^B) (hs : 𝒩 s ≤ Z^b)
    (hsize : 2*((B+b+M)/ell) ≤ P.card)
    (hrowNorm : ∀ h ∈ rows,𝒩 ⟮h⟯ ≤ Z^M) :
    (∑ h ∈ rows, ‖CenteredMomentGaussEnergy.gaussPolynomial S a ha c h‖^2) ≤
      8/(P.card:ℝ)*
        ((M+6*L)/ell*(∑ y ∈ eligiblePairs rows (elementPool P) (eligible R s) |>.image outputRow,
          ‖CenteredMomentGaussEnergy.gaussPolynomial S a ha c y‖^2)+
          ∑ x ∈ eligiblePairs rows (elementPool P) <| eligible R s,errorEnergy S a ha c x.1 x.2) := by
  have hb := gauss_energy_amplification S a ha c rows (elementPool P) (eligible R s) hrows
    (fun p hpP => elementPool_data P hp hbad p hpP |>.1)
    (fun p hpP => elementPool_data P hp hbad p hpP |>.2.2.2.1)
    (fun p hpP => elementPool_data P hp hbad p hpP |>.2.2.2.2.1)
    (fun p hpP => elementPool_data P hp hbad p hpP |>.2.2.2.2.2)
    (fun p hpP => elementPool_data P hp hbad p hpP |>.2.2.1)
    (fun h hh p hpP he => eligible_not_dvd_row R s h p he)
    ((P.card:ℝ)/2) (by positivity)
    (fun h hh => uniform_eligible_pool P hp hbad R s hR0 hs0 Z ell B b M hZ hell hlower hR hs hsize h (hrows h hh) <| hrowNorm h hh)
    Z ell M L hZ hell
    (fun p hpP => hlower ⟮p⟯ (elementPool_data P hp hbad p hpP).2.1)
    (fun p hpP => hupper ⟮p⟯ (elementPool_data P hp hbad p hpP).2.1)
    hrowNorm
  convert hb using 1 ; ring

end OAI.SevenEighths.CenteredMomentAmplificationEligibility

namespace OAI.SevenEighths.CenteredMomentAmplificationSlotGap
open scoped Classical
open Filter

theorem eventually_scale_gap (b η ell : ℝ) (hgap : η < ell) :
    ∀ᶠ Z : ℝ in atTop, 1 ≤ Z ∧ b*Z^η < Z^ell := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hgap) |>.eventually <| eventually_gt_atTop b),eventually_ge_atTop (1:ℝ)] with Z hz hZ
  refine ⟨hZ,?_⟩
  have hZ0 := zero_lt_one.trans_le hZ
  have hh := mul_lt_mul_of_pos_right hz <| Real.rpow_pos_of_pos hZ0 η
  rwa [← Real.rpow_add hZ0,sub_add_cancel] at hh

theorem amplifier_not_dvd_slot (P Q : EisIdeal) (hP : Prime P) (hQ : Prime Q)
    (Z ell η b : ℝ) (hgap : b*Z^η < Z^ell)
    (hPN : Z^ell ≤ 𝒩 P) (hQN : 𝒩 Q ≤ b*Z^η) :
    ¬P∣Q := by
  intro hd
  have he := prime_dvd_prime_iff_eq hP hQ |>.mp hd
  subst Q
  linarith

theorem live_profile_norm_bound (W : ℝ → ℂ) (b Z z η : ℝ) (I : EisIdeal)
    (hb : 0 ≤ b) (hZ : 1 ≤ Z) (hz : z ≤ η)
    (hs : Function.support W ⊆ Set.Iic b)
    (hW : W (𝒩 I/Z^z) ≠ 0) :
    𝒩 I ≤ b*Z^η := by
  have h := div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hZ) _) |>.mp <| hs hW
  exact h.trans <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ hz) hb

end OAI.SevenEighths.CenteredMomentAmplificationSlotGap
