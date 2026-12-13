module

public import OAI.NumberTheory.DirichletL.Detector.GramJointSource
public import OAI.NumberTheory.DirichletL.Detector.LowGramDiagonal

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

section
open scoped Classical
open CanonicalQuadraticSieve

abbrev SupportedIdeal := {I : EisIdeal // Supported I}

section
variable (I D : EisIdeal) (hI : Supported I) (hd : D∣I)
include hI hd

lemma gram_supported_divisor : Supported D := by
  obtain ⟨J,rfl⟩ := hd
  exact (supported_mul_iff D J).mp hI |>.1

lemma gram_supported_quotient :
    Supported <| idealQuotient D I := gram_supported_divisor I _ hI <| idealQuotient_dvd hd

end

section
variable (I J : SupportedIdeal)

def gcdCommon : SupportedIdeal :=
  ⟨gcd I.val J.val,gram_supported_divisor I.val _ I.property <| gcd_dvd_left _ _⟩

def gcdLeft : SupportedIdeal :=
  ⟨idealQuotient (gcdCommon I J).val I.val,
    gram_supported_quotient I.val _ I.property <| gcd_dvd_left _ _⟩

def gcdRight : SupportedIdeal :=
  ⟨idealQuotient (gcdCommon I J).val J.val,
    gram_supported_quotient J.val _ J.property <| gcd_dvd_right _ _⟩

lemma gcd_residual_coprime : IsCoprime (gcdLeft I J).val (gcdRight I J).val :=
  gcd_eq_iff_quotient_coprime _ _ _ (gcdCommon I J).property.1
    (gcd_dvd_left _ _) (gcd_dvd_right _ _) |>.mp rfl

lemma gcd_common_left : (gcdCommon I J).val*(gcdLeft I J).val=I.val :=
  idealQuotient_mul <| gcd_dvd_left _ _

lemma gcd_common_right : (gcdCommon I J).val*(gcdRight I J).val=J.val :=
  idealQuotient_mul <| gcd_dvd_right _ _

end

abbrev CoprimeTriple := {t : SupportedIdeal×SupportedIdeal×SupportedIdeal // IsCoprime t.2.1.val t.2.2.val}

def gcdTriple (p : SupportedIdeal×SupportedIdeal) : CoprimeTriple :=
  ⟨(gcdCommon p.1 p.2,gcdLeft p.1 p.2,gcdRight p.1 p.2),gcd_residual_coprime p.1 p.2⟩

def multiplyTriple (t : CoprimeTriple) : SupportedIdeal×SupportedIdeal :=
  (⟨t.val.1.val*t.val.2.1.val,supported_mul_iff _ _ |>.mpr ⟨t.val.1.property,t.val.2.1.property⟩⟩,
   ⟨t.val.1.val*t.val.2.2.val,supported_mul_iff _ _ |>.mpr ⟨t.val.1.property,t.val.2.2.property⟩⟩)

lemma gcdTriple_multiply (t : CoprimeTriple) : gcdTriple (multiplyTriple t)=t := by
  have he : gcd (t.val.1.val*t.val.2.1.val) (t.val.1.val*t.val.2.2.val)=t.val.1.val := by
    rw [_root_.gcd_mul_left,normalize_eq,Ideal.isCoprime_iff_gcd.mp t.property,mul_one]
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext he
  · apply Prod.ext <;> apply Subtype.ext
    · change idealQuotient (gcd _ _) (t.val.1.val*t.val.2.1.val)=t.val.2.1.val
      dsimp only [multiplyTriple]
      rw [he]
      exact mul_left_cancel₀ t.val.1.property.1 <| idealQuotient_mul <| dvd_mul_right _ _
    · change idealQuotient (gcd _ _) (t.val.1.val*t.val.2.2.val)=t.val.2.2.val
      dsimp only [multiplyTriple]
      rw [he]
      exact mul_left_cancel₀ t.val.1.property.1 <| idealQuotient_mul <| dvd_mul_right _ _

end

section
open scoped Classical
open CanonicalQuadraticSieve ConcreteTraceCRT CenteredMomentCorrelation
open CenteredMomentSupportedCorrelation

lemma actual_common_frequency_zero (C n₁ n₂ j : Eis)
    (hC : Supported ⟮C⟯) (h₁ : Supported ⟮n₁⟯)
    (h₂ : Supported ⟮n₂⟯) (hj : ¬C∣j) :
    actualCorrelation (C*n₁) (C*n₂) (supported_mul_elements C n₁ hC h₁)
      (supported_mul_elements C n₂ hC h₂) j=0 := by
  let := finite_quotient_span <| mul_ne_zero (supported_element_ne_zero C hC) <| supported_element_ne_zero n₁ h₁
  let := finite_quotient_span <| mul_ne_zero (supported_element_ne_zero C hC) <| supported_element_ne_zero n₂ h₂
  let : Fintype <| Eis⧸⟮C*n₁⟯ := Fintype.ofFinite _
  let : Fintype <| Eis⧸⟮C*n₂⟯ := Fintype.ofFinite _
  exact fullModulusCorrelation_eq_zero_of_common_not_dvd _ _ C j _ _
    (dvd_mul_right _ _) (dvd_mul_right _ _) hj

lemma tsum_element_divisible (C : Eis) (hC : C≠0) (f : Eis→ℂ) :
    (∑'j : Eis,if C∣j then f j else 0)=∑'k : Eis,f (C*k) := by
  have hinj : Function.Injective (C*·) := fun _ _ h=>mul_left_cancel₀ hC h
  have hs : Function.support (fun j : Eis=>if C∣j then f j else 0)⊆Set.range (C*·) := by
    intro j hj
    have hd : C∣j := by by_contra h;simp [h] at hj
    obtain ⟨k,rfl⟩ := hd
    exact ⟨k,rfl⟩
  exact Eq.trans (hinj.tsum_eq hs).symm <| by simp

theorem actual_common_frequency_tsum (C n₁ n₂ : Eis)
    (hC : Supported ⟮C⟯) (h₁ : Supported ⟮n₁⟯)
    (h₂ : Supported ⟮n₂⟯) (W : Eis→ℂ) :
    (∑'j : Eis,actualCorrelation (C*n₁) (C*n₂) (supported_mul_elements C n₁ hC h₁)
      (supported_mul_elements C n₂ hC h₂) j*W j)=
      ∑'k : Eis,actualCorrelation (C*n₁) (C*n₂) (supported_mul_elements C n₁ hC h₁)
        (supported_mul_elements C n₂ hC h₂) (C*k)*W (C*k) := by
  rw [←tsum_element_divisible C (supported_element_ne_zero C hC) fun j=>
    actualCorrelation (C*n₁) (C*n₂) (supported_mul_elements C n₁ hC h₁)
      (supported_mul_elements C n₂ hC h₂) j*W j]
  apply tsum_congr
  intro j
  by_cases hj : C∣j
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj,actual_common_frequency_zero C n₁ n₂ j hC h₁ h₂ hj,zero_mul]

end

section
open scoped Classical
open CanonicalQuadraticSieve CompletedGauss

abbrev DivisibleSupported (D : SupportedIdeal) := {I : SupportedIdeal // D.val∣I.val}

def supportedIdealProduct (D J : SupportedIdeal) : SupportedIdeal :=
  ⟨D.val*J.val,supported_mul_iff _ _ |>.mpr ⟨D.property,J.property⟩⟩

def supportedDilationEquiv (D : SupportedIdeal) : SupportedIdeal≃DivisibleSupported D where
  toFun J := ⟨supportedIdealProduct D J,dvd_mul_right _ _⟩
  invFun I := ⟨idealQuotient D.val I.val.val,gram_supported_quotient I.val.val D.val I.val.property I.property⟩
  left_inv J := by
    apply Subtype.ext
    exact mul_left_cancel₀ D.property.1 <| idealQuotient_mul <| dvd_mul_right D.val J.val
  right_inv I := by
    apply Subtype.ext
    apply Subtype.ext
    exact idealQuotient_mul I.property

lemma supported_dilation_generator (D J : SupportedIdeal) :
    primaryGenerator (supportedIdealProduct D J).val=primaryGenerator D.val*primaryGenerator J.val :=
  primaryGenerator_mul _ _

lemma supported_dilation_norm (D J : SupportedIdeal) :
    Ideal.absNorm (supportedIdealProduct D J).val=Ideal.absNorm D.val*Ideal.absNorm J.val :=
  map_mul Ideal.absNorm _ _

theorem supported_divisor_tsum (D : SupportedIdeal) (f : SupportedIdeal→ℂ) :
    (∑'I : SupportedIdeal,if D.val∣I.val then f I else 0)=
      ∑'J : SupportedIdeal,f (supportedIdealProduct D J) := by
  change (∑'I : SupportedIdeal,{I : SupportedIdeal | D.val∣I.val}.indicator f I)=_
  rw [←tsum_subtype (s:={I : SupportedIdeal | D.val∣I.val}) (f:=f)]
  exact (supportedDilationEquiv D).tsum_eq (fun I =>f I.val) |>.symm

theorem supported_divisor_pair_tsum (D : SupportedIdeal) (f : SupportedIdeal→SupportedIdeal→ℂ) :
    (∑'I : SupportedIdeal,∑'J : SupportedIdeal,
      if D.val∣I.val ∧ D.val∣J.val then f I J else 0)=
      ∑'I : SupportedIdeal,∑'J : SupportedIdeal,
        f (supportedIdealProduct D I) (supportedIdealProduct D J) := by
  have hinner (I : SupportedIdeal) : (∑'J : SupportedIdeal,if D.val∣I.val ∧ D.val∣J.val then f I J else 0)=
      if D.val∣I.val then ∑'J : SupportedIdeal,f I (supportedIdealProduct D J) else 0 := by
    by_cases hI : D.val∣I.val
    · simp only [hI,true_and,ite_true]
      apply supported_divisor_tsum
    · simp [hI]
  simp_rw [hinner]
  apply supported_divisor_tsum

end
open scoped Classical
open CompletedGauss

lemma gcd_generator_left (I J : SupportedIdeal) :
    primaryGenerator I.val=primaryGenerator (gcdCommon I J).val*primaryGenerator (gcdLeft I J).val := by
  rw [←primaryGenerator_mul,gcd_common_left]

lemma gcd_generator_right (I J : SupportedIdeal) :
    primaryGenerator J.val=primaryGenerator (gcdCommon I J).val*primaryGenerator (gcdRight I J).val := by
  rw [←primaryGenerator_mul,gcd_common_right]

end OAI.SevenEighths.ProbeGramCommon
