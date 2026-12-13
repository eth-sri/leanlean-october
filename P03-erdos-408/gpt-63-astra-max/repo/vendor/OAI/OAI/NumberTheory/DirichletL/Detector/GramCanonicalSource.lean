module

public import OAI.NumberTheory.DirichletL.Detector.GramCommonSource
public import OAI.NumberTheory.DirichletL.Detector.GramSourceBlock
public import OAI.NumberTheory.DirichletL.CenteredExceptionalProfile
public import OAI.NumberTheory.DirichletL.Detector.GramLatticeWindow

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

section
open scoped Classical
open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss RayFourExpansion
open IdealMobiusDivisorSum UniqueFactorizationMonoid

abbrev GramFrequency := {k : Eis // k≠0}
abbrev GramPrime (C : SupportedIdeal) := {P : EisIdeal // P∈IdealMobiusDivisorSum.primeSupport C.val}
def gramPrime (C : SupportedIdeal) (P : GramPrime C) : EisIdeal := P.val

instance gramPrimeMaximal (C : SupportedIdeal) (P : GramPrime C) : gramPrime C P |>.IsMaximal :=
  Ideal.isPrime_of_prime (support_prime P.property) |>.isMaximal (support_prime P.property).ne_zero

section
variable (C : SupportedIdeal)

section
variable (P : GramPrime C)

def gramExponent : ℕ := normalizedFactors C.val |>.count P.val

lemma gramExponent_pos : 1≤gramExponent C P :=
  Multiset.count_pos.mpr <| Multiset.mem_toFinset.mp P.property

lemma gramPrime_good : λ₀∉gramPrime C P :=
  supported_factors_good C.val C.property P.val (Multiset.mem_toFinset.mp P.property) |>.2.1

end

lemma gramPrime_coprime : Pairwise <| Function.onFun IsCoprime <| gramPrime C := fun P Q hpq => Ideal.isCoprime_of_isMaximal <| Subtype.val_injective.ne hpq
lemma gramPrime_product : C.val=∏P : GramPrime C,gramPrime C P^gramExponent C P := Eq.trans (Ideal.prod_normalizedFactors_eq_self C.property.1).symm <| Eq.trans (Finset.prod_multiset_count _) (Finset.prod_coe_sort _ _).symm

end

instance gramPrimePowerFinite (C : SupportedIdeal) (P : GramPrime C) :
    Finite <| Eis⧸gramPrime C P^gramExponent C P :=
  Ring.HasFiniteQuotients.finiteQuotient <| pow_ne_zero _ (support_prime P.property).ne_zero

instance gramPrimePowerFintype (C : SupportedIdeal) (P : GramPrime C) :
    Fintype <| Eis⧸gramPrime C P^gramExponent C P := Fintype.ofFinite _

instance gramProductFinite (C : SupportedIdeal) : Finite <| Eis⧸∏P : GramPrime C,gramPrime C P^gramExponent C P := by
  apply Ring.HasFiniteQuotients.finiteQuotient
  rw [←gramPrime_product C]
  exact C.property.1

instance gramProductFintype (C : SupportedIdeal) : Fintype <| Eis⧸∏P : GramPrime C,gramPrime C P^gramExponent C P := Fintype.ofFinite _

structure GramNumeratorData (k : GramFrequency) where
  unit : Eisˣ
  lambdaExponent : ℕ
  twoExponent : ℕ
  good : Eis
  supported : Supported ⟮good⟯
  primary : λ₀^2∣good-1
  factor : k.val=unit.val*λ₀^lambdaExponent*(2:Eis)^twoExponent*good

lemma gramNumeratorData_nonempty (k : GramFrequency) : Nonempty <| GramNumeratorData k := by
  obtain ⟨u,a,b,r,hr,hpr,hf⟩ := exists_supported_numerator_factorization k.val k.property
  exact ⟨⟨u,a,b,r,hr,hpr,hf⟩⟩

def gramNumeratorData (k : GramFrequency) : GramNumeratorData k := Classical.choice <| gramNumeratorData_nonempty k

section
variable (S : EisIdeals) (hS : ∀p∈S,p.IsMaximal) (σ : RayRing) (C : SupportedIdeal)
  (k : GramFrequency) (n m : Eis)

def canonicalJoint : ℂ :=
  let f:=gramNumeratorData k
  jointExtension S hS σ (primaryGenerator C.val) k.val f.unit f.lambdaExponent f.twoExponent
    f.good f.supported (gramPrime C) (gramPrime_good C) (gramExponent C) n m

lemma canonicalJoint_norm : ‖canonicalJoint S hS σ C k n m‖≤𝒩 C.val := by
  simpa only [←gramPrime_product C,canonicalJoint] using (jointExtension_norm S hS σ (primaryGenerator C.val) k.val
    (gramNumeratorData k).unit (gramNumeratorData k).lambdaExponent (gramNumeratorData k).twoExponent
    (gramNumeratorData k).good (gramNumeratorData k).supported (gramPrime C) (gramPrime_good C)
    (gramExponent C) (gramExponent_pos C) n m)

end
open CenteredExceptionalCount

variable (S : EisIdeals) (hS : ∀p∈S,p.IsMaximal) (C : SupportedIdeal)

def exceptionalModulus : EisIdeal :=
  jointFixedModulus S hS*C.val

lemma exceptionalModulus_nonzero :
    exceptionalModulus S hS C≠0 := mul_ne_zero (jointFixedModulus_nonzero S hS) C.property.1

lemma exceptionalModulus_norm :
    Ideal.absNorm (exceptionalModulus S hS C)=Ideal.absNorm (jointFixedModulus S hS)*Ideal.absNorm C.val :=
  map_mul Ideal.absNorm _ _

def ExceptionalFrequency (k : GramFrequency) : Prop :=
  ∀p∉IdealMobiusDivisorSum.primeSupport (exceptionalModulus S hS C),valuation ⟮k.val⟯ p%6=0

lemma nonexceptional_prime (k : GramFrequency)
    (hk : ¬ExceptionalFrequency S hS C k) :
    ∃p : EisIdeal,Prime p ∧ p∉IdealMobiusDivisorSum.primeSupport (exceptionalModulus S hS C) ∧
      ¬6∣(normalizedFactors ⟮k.val⟯).count p := by
  unfold ExceptionalFrequency at hk
  push Not at hk
  obtain ⟨p,hp,he⟩ := hk
  have hcount : (normalizedFactors ⟮k.val⟯).count p≠0 := by
    intro hz
    apply he
    simp [valuation,hz]
  exact ⟨p,(prime_of_normalized_factor p <| Multiset.count_pos.mp <| Nat.pos_of_ne_zero hcount),hp,fun hd=>he <| Nat.mod_eq_zero_of_dvd hd⟩

variable (p : EisIdeal) (hp : Prime p)
  (hout : p∉IdealMobiusDivisorSum.primeSupport (exceptionalModulus S hS C))
include hp hout

lemma outside_exceptional_not_dvd :
    (¬p∣jointFixedModulus S hS) ∧ (¬p∣∏i : GramPrime C,gramPrime C i) := by
  have hnot : ¬p∣exceptionalModulus S hS C := by
    intro hd
    apply hout
    exact Multiset.mem_toFinset.mpr <| Ideal.mem_normalizedFactors_iff (exceptionalModulus_nonzero S hS C) |>.mpr
      ⟨Ideal.isPrime_of_prime hp,Ideal.dvd_iff_le.mp hd⟩
  refine ⟨fun hd=>hnot <| dvd_mul_of_dvd_left hd _,?_⟩
  intro hd
  apply hnot
  apply dvd_mul_of_dvd_right
  apply dvd_trans hd
  calc
    _∣∏i : GramPrime C,gramPrime C i^gramExponent C i :=
      Finset.prod_dvd_prod_of_dvd _ _ fun i _=>dvd_pow_self _ <| Nat.one_le_iff_ne_zero.mp <| gramExponent_pos C i
    _=C.val := gramPrime_product C |>.symm

lemma outside_exceptional_good :
    λ₀∉p ∧ ringChar (Eis⧸p)≠2 := by
  let := Ideal.isPrime_of_prime hp |>.isMaximal hp.ne_zero
  have hh := CenteredExceptionalProfile.outside_fixed_support _ (exceptionalModulus_nonzero S hS C) (le_trans Ideal.mul_le_left Ideal.mul_le_right) p hp hout
  exact ⟨hh.1,ActualEisensteinCubic.quotient_char_ne_two_of_two_not_mem p hh.2.1⟩

end
open scoped Classical ContDiff
open CanonicalQuadraticSieve CompletedGauss RayFourExpansion ConcreteTraceCRT

def canonicalLatticeBlock (S : EisIdeals) (hS : ∀p∈S,p.IsMaximal) (σ : RayRing)
    (C : SupportedIdeal) (k : GramFrequency) (d : Eis) (W : ℝ→ℂ) (U : 𝒮ℂ)
    (v T N : ℝ) : ℂ :=
  ∑'m : Eis×Eis,canonicalJoint S hS σ C k (d*m.1) (d*m.2)*
    shellProfile W v U T (‖eisEmbedding m.1‖^2/N) (‖eisEmbedding m.2‖^2/N)

theorem canonical_nonexceptional_block (A B : ℕ) (hA : 2<A) (a₀ b₀ : ℝ)
    (ha₀ : 0<a₀) (hab : a₀<b₀) :
    ∃(J : ℕ)(H : Finset (ℕ×ℕ)),
      ∀(W : ℝ→ℂ)(_hs : Function.support W⊆Set.Icc a₀ b₀)(_hW : ContDiff ℝ ∞ W),
      ∃K : ℝ,0<K ∧ ∀(S : EisIdeals)(hS : ∀p∈S,p.IsMaximal)(σ : RayRing)
      (C : SupportedIdeal)(k : GramFrequency),¬ExceptionalFrequency S hS C k→
      ∀(d : Eis)(U : 𝒮ℂ)(v T N : ℝ),0≤T→0<N→
        ‖canonicalLatticeBlock S hS σ C k d W U v T N‖≤
        K*H.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J/(1+T)^B*
          𝒩 C.val*N^2*
          min 1 ((𝒩 (jointFixedModulus S hS)*Ideal.absNorm C.val*
            Ideal.absNorm ⟮k.val⟯/N)^A) := by
  obtain ⟨J,H,hsource⟩ := literal_nonexceptional_source A B hA a₀ b₀ ha₀ hab
  refine ⟨J,H,?_⟩
  intro W hs hW
  obtain ⟨K,hK,hsource⟩ := hsource W hs hW
  refine ⟨K,hK,?_⟩
  intro S hS σ C k hk d U v T N hT hN
  obtain ⟨p,hp,hout,he⟩ := nonexceptional_prime S hS C k hk
  let := Ideal.isPrime_of_prime hp |>.isMaximal hp.ne_zero
  have hg := outside_exceptional_good S hS C p hp hout
  have hd := outside_exceptional_not_dvd S hS C p hp hout
  have hcspan := primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ C.property) |>.1
  have hh := hsource S hS σ (primaryGenerator C.val) k.val
    (supported_primaryGenerator_ne_zero _ C.property) k.property
    (gramNumeratorData k).unit (gramNumeratorData k).lambdaExponent (gramNumeratorData k).twoExponent
    (gramNumeratorData k).good (gramNumeratorData k).supported (gramNumeratorData k).factor
    (gramPrime C) (gramPrime_good C) (gramExponent C) (gramExponent_pos C) (hcspan.trans <| gramPrime_product C)
    p hp.ne_zero hg.1 hg.2 hd.1 hd.2 he U v T hT d N hN
  simpa only [canonicalLatticeBlock,canonicalJoint,hcspan] using hh.2

open ProbePhysical CenteredMomentMobiusRegroup UniqueFactorizationMonoid
open CenteredMomentSupportedCorrelation EisensteinSchwartzPoisson

variable (S : EisIdeals) (hS : ∀p∈S,p.IsMaximal) (hbad : fixedBadPrimes⊆S) (σ : RayRing)
  (C : SupportedIdeal) (k : GramFrequency) (W : ℝ→ℂ) (hW : HasCompactSupport W) (Y Q : ℝ)
  (hY : 0<Y) (hQ : 0<Q) (U : 𝒮ℂ) (v : ℝ)

def originalCommonBlock : ℂ :=
  let N:=commonResidualScale C Y
  let hN:=commonResidualScale_pos C Y hY
  let F:=lowGaussColumns W hW N hN
  (∑I∈F,∑J∈F,if IsCoprime I.val J.val then
      lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C I)*
        lowGramProfile W v (𝒩 (supportedIdealProduct C I).val/Y)*
      star (lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C J)*
        lowGramProfile W v (𝒩 (supportedIdealProduct C J).val/Y))*
      actualCorrelation (primaryGenerator (supportedIdealProduct C I).val)
        (primaryGenerator (supportedIdealProduct C J).val)
        (supported_span_primaryGenerator_iff _ |>.mpr (supportedIdealProduct C I).property)
        (supported_span_primaryGenerator_iff _ |>.mpr (supportedIdealProduct C J).property)
        (primaryGenerator C.val*k.val)*
      paperRadialFourier U (Q*‖eisEmbedding <| primaryGenerator C.val*k.val‖^2/
        ‖eisEmbedding <| primaryGenerator (supportedIdealProduct C I).val*primaryGenerator (supportedIdealProduct C J).val‖^2)
      else 0)

include hbad hQ in
theorem originalCommonBlock_eq_lattice :
    originalCommonBlock S hS σ C k W hW Y Q hY U v=
      ∑D∈divisorPool (lowGaussColumns W hW (commonResidualScale C Y) <| commonResidualScale_pos C Y hY) Subtype.val,
        (moebius D:ℂ)*canonicalLatticeBlock S hS σ C k (primaryGenerator D) W U v
          (frequencyScale C k.val Y Q) (commonResidualScale C Y/Ideal.absNorm D) := by
  have hh := original_common_window_source S hS hbad σ C k.val
    (gramNumeratorData k).unit (gramNumeratorData k).lambdaExponent (gramNumeratorData k).twoExponent
    (gramNumeratorData k).good (gramNumeratorData k).supported (gramNumeratorData k).primary
    (gramNumeratorData k).factor (gramPrime C) (gramPrime_good C) (gramExponent C)
    (gramExponent_pos C) (gramPrime_coprime C) (gramPrime_product C) W hW Y Q hY hQ U v
  change originalCommonBlock S hS σ C k W hW Y Q hY U v=_ at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro D hD
  congr 1
  have hD0 := divisorPool_supported _ D hD |>.1
  exact shell_lattice_summable W hW _ (div_pos (commonResidualScale_pos C Y hY) <| by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD0) U v (frequencyScale C k.val Y Q)
    (fun n m=>canonicalJoint S hS σ C k (primaryGenerator D*n) <| primaryGenerator D*m) |>.tsum_prod.symm

end OAI.SevenEighths.ProbeGramCommon
