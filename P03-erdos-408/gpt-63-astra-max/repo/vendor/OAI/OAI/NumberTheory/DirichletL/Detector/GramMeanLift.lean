module

public import OAI.NumberTheory.DirichletL.Moments.Support

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

section
open scoped Classical
open CenteredMomentCorrelation
variable {A : Type*} [CommRing A] [IsDomain A]

abbrev ResidueQ (a : A) := A⧸⟮a⟯

section
variable (C n₁ n₂ k : A)

def condition (p : ResidueQ (C*n₁) × ResidueQ (C*n₂)) : Prop :=
  scaledResidue (C*n₁) (C*n₂) (C*n₁*(C*n₂)) rfl p.1-
    scaledResidue (C*n₂) (C*n₁) (C*n₁*(C*n₂)) (mul_comm _ _) p.2=
    Ideal.Quotient.mk ⟮C*n₁*(C*n₂)⟯ (C*k)

abbrev Solutions := {p : ResidueQ (C*n₁) × ResidueQ (C*n₂) // condition C n₁ n₂ k p}

end

def leftParam (C n₁ b k : A) (t : ResidueQ C) : ResidueQ <| C*n₁ :=
  Ideal.Quotient.mk _ (b*k)+scaledResidue C n₁ (C*n₁) rfl t

def rightParam (C n₂ a k : A) (t : ResidueQ C) : ResidueQ <| C*n₂ :=
  Ideal.Quotient.mk _ (-a*k)+scaledResidue C n₂ (C*n₂) rfl t

omit [IsDomain A] in
@[simp] lemma leftParam_mk (C n₁ b k t : A) :
    leftParam C n₁ b k (Ideal.Quotient.mk _ t)=Ideal.Quotient.mk _ (b*k+n₁*t) := rfl

omit [IsDomain A] in
@[simp] lemma rightParam_mk (C n₂ a k t : A) :
    rightParam C n₂ a k (Ideal.Quotient.mk _ t)=Ideal.Quotient.mk _ (-a*k+n₂*t) := rfl

section
variable (C n₁ n₂ a b k : A) (hab : a*n₁+b*n₂=1)
include hab

omit [IsDomain A] in
lemma param_condition (t : ResidueQ C) :
    condition C n₁ n₂ k (leftParam C n₁ b k t,rightParam C n₂ a k t) := by
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [leftParam_mk,rightParam_mk]
  unfold condition
  rw [scaledResidue_congruence]
  have he : C*n₂*(b*k+n₁*t)-C*n₁*(-a*k+n₂*t)-C*k=C*k*(a*n₁+b*n₂-1) := by ring
  rw [he,hab,sub_self,mul_zero]
  exact dvd_zero _

def param (t : ResidueQ C) : Solutions C n₁ n₂ k :=
  ⟨(leftParam C n₁ b k t,rightParam C n₂ a k t),param_condition C n₁ n₂ a b k hab t⟩

lemma param_injective (hn₁ : n₁≠0) :
    Function.Injective <| param C n₁ n₂ a b k hab := by
  intro t u he
  have hl := congrArg (·.val.1) he
  apply scaledResidue_injective C n₁ (C*n₁) rfl hn₁
  exact add_left_cancel hl

end

lemma condition_divided (C n₁ n₂ k x y : A) (hC : C≠0)
    (hc : condition C n₁ n₂ k (Ideal.Quotient.mk _ x,Ideal.Quotient.mk _ y)) :
    C*n₁*n₂∣n₂*x-n₁*y-k := by
  unfold condition at hc
  rw [scaledResidue_congruence] at hc
  exact mul_dvd_mul_iff_left hC |>.mp <| by convert hc using 1 <;> ring

variable (C n₁ n₂ a b k : A) (hC : C≠0) (hn₁ : n₁≠0) (hab : a*n₁+b*n₂=1)
include hC

lemma param_surjective :
    Function.Surjective <| param C n₁ n₂ a b k hab := by
  intro p
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective p.val.1
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective p.val.2
  have hd := condition_divided C n₁ n₂ k x y hC <| by
    rw [hx,hy]
    exact p.property
  refine ⟨Ideal.Quotient.mk _ <| a*x+b*y,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change leftParam C n₁ b k (Ideal.Quotient.mk _ <| a*x+b*y)=p.val.1
    rw [leftParam_mk,←hx,Ideal.Quotient.eq]
    apply Ideal.mem_span_singleton.mpr
    have hh := dvd_mul_right (C*n₁) n₂ |>.trans hd
    rw [show b*k+n₁*(a*x+b*y)-x= -b*(n₂*x-n₁*y-k) by
      linear_combination x*hab]
    exact dvd_mul_of_dvd_right hh _
  · change rightParam C n₂ a k (Ideal.Quotient.mk _ <| a*x+b*y)=p.val.2
    rw [rightParam_mk,←hy,Ideal.Quotient.eq]
    apply Ideal.mem_span_singleton.mpr
    have hh : C*n₂∣n₂*x-n₁*y-k := by
      apply dvd_trans _ hd
      exact ⟨n₁,by ring⟩
    rw [show -a*k+n₂*(a*x+b*y)-y=a*(n₂*x-n₁*y-k) by
      linear_combination y*hab]
    exact dvd_mul_of_dvd_right hh _

def solutionEquiv : ResidueQ C≃Solutions C n₁ n₂ k :=
  Equiv.ofBijective (param C n₁ n₂ a b k hab)
    ⟨param_injective C n₁ n₂ a b k hab hn₁,param_surjective C n₁ n₂ a b k hC hab⟩

end

section
open scoped Classical
open CenteredMomentCorrelation
variable {R : Type*} [CommRing R]

def bezoutPairEquiv (n₁ n₂ a b : R) (hab : a*n₁+b*n₂=1) : R×R≃R×R where
  toFun p := (b*p.2+n₁*p.1,-a*p.2+n₂*p.1)
  invFun p := (a*p.1+b*p.2,n₂*p.1-n₁*p.2)
  left_inv p := by
    apply Prod.ext
    · dsimp only
      linear_combination p.1*hab
    · dsimp only
      linear_combination p.2*hab
  right_inv p := by
    apply Prod.ext
    · dsimp only
      linear_combination p.1*hab
    · dsimp only
      linear_combination p.2*hab

variable [Fintype R] (n₁ n₂ a b k : R) (hab : a*n₁+b*n₂=1) (f g : R→ℂ)
include hab

theorem fullCorrelation_bezout :
    fullCorrelation (n₂*·) (n₁*·) f g k=
      ∑t : R,f (b*k+n₁*t)*star (g <| -a*k+n₂*t) := by
  unfold fullCorrelation
  rw [←Fintype.sum_prod_type fun p =>if n₂*p.1-n₁*p.2=k then f p.1*star (g p.2) else 0]
  have he := Fintype.sum_equiv (bezoutPairEquiv n₁ n₂ a b hab)
    (fun p =>if p.2=k then f (b*p.2+n₁*p.1)*star (g <| -a*p.2+n₂*p.1) else 0)
    (fun p =>if n₂*p.1-n₁*p.2=k then f p.1*star (g p.2) else 0) (by
      intro p
      have hh : n₂*(b*p.2+n₁*p.1)-n₁*(-a*p.2+n₂*p.1)=p.2 := by
        linear_combination p.2*hab
      change (if p.2=k then _ else 0)=(if n₂*(b*p.2+n₁*p.1)-n₁*(-a*p.2+n₂*p.1)=k then _ else 0)
      rw [hh]
      rfl) |>.symm
  rw [he,Fintype.sum_prod_type]
  simp

theorem fullCorrelation_bezout_norm (hf : ∀x,‖f x‖≤1) (hg : ∀x,‖g x‖≤1) :
    ‖fullCorrelation (n₂*·) (n₁*·) f g k‖≤(Fintype.card R:ℝ) := by
  rw [fullCorrelation_bezout n₁ n₂ a b k hab]
  calc
    _ ≤ ∑_t : R,(1:ℝ) :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro t ht
      rw [norm_mul,norm_star]
      bound
    _ = _ := by simp

end

section
open scoped Classical
open CenteredMomentCorrelation
variable {A : Type*} [CommRing A] [IsDomain A]

omit [IsDomain A] in
lemma fullModulusCorrelation_solutions (C n₁ n₂ k : A)
    [Fintype <| ResidueQ <| C*n₁] [Fintype <| ResidueQ <| C*n₂]
    (χ : MulChar (ResidueQ <| C*n₁) ℂ) (ψ : MulChar (ResidueQ <| C*n₂) ℂ) :
    fullModulusCorrelation (C*n₁) (C*n₂) χ ψ (C*k)=
      ∑p : Solutions C n₁ n₂ k,χ p.val.1*star (ψ p.val.2) := by
  unfold fullModulusCorrelation fullCorrelation
  change (∑x : ResidueQ (C*n₁),∑y : ResidueQ (C*n₂),
    if condition C n₁ n₂ k (x,y) then χ x*star (ψ y) else 0)=_
  rw [←Fintype.sum_prod_type fun p : ResidueQ (C*n₁)×ResidueQ (C*n₂)=>
    if condition C n₁ n₂ k p then χ p.1*star (ψ p.2) else 0]
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

theorem fullModulusCorrelation_parameter (C n₁ n₂ a b k : A) (hC : C≠0) (hn₁ : n₁≠0)
    (hab : a*n₁+b*n₂=1)
    [Fintype <| ResidueQ C] [Fintype <| ResidueQ <| C*n₁] [Fintype <| ResidueQ <| C*n₂]
    (χ : MulChar (ResidueQ <| C*n₁) ℂ) (ψ : MulChar (ResidueQ <| C*n₂) ℂ) :
    fullModulusCorrelation (C*n₁) (C*n₂) χ ψ (C*k)=
      ∑t : ResidueQ C,χ (leftParam C n₁ b k t)*star (ψ <| rightParam C n₂ a k t) := by
  rw [fullModulusCorrelation_solutions]
  symm
  exact Fintype.sum_equiv (solutionEquiv C n₁ n₂ a b k hC hn₁ hab) _ _ fun _=>rfl

end

section
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge CenteredMomentCorrelation
open CenteredMomentCanonical

lemma finiteField_local_norm {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (u v k : F) (huv : u≠0 ∨ v≠0) :
    ‖localCorrelation χ u v k‖≤(Fintype.card F:ℝ) := by
  rcases huv with hu|hv
  · exact fullCorrelation_bezout_norm u v u⁻¹ 0 k (by simp [hu]) χ χ
      (FiniteRayExpansion.norm_char_le_one χ) <| FiniteRayExpansion.norm_char_le_one χ
  · exact fullCorrelation_bezout_norm u v 0 v⁻¹ k (by simp [hv]) χ χ
      (FiniteRayExpansion.norm_char_le_one χ) <| FiniteRayExpansion.norm_char_le_one χ

section
variable (P : EisIdeal) [P.IsMaximal] (hg : goodLambda∉P) (c : ℕ)

def localExtension (n₁ n₂ k : Eis) : ℂ := by
  letI : Fintype <| Eis⧸P := Fintype.ofFinite _
  letI : Field <| Eis⧸P := Ideal.Quotient.field P
  exact if n₁∈P ∧ n₂∈P then 0 else (Ideal.absNorm P:ℂ)^(c-1)*
    localCorrelation (actualSextic P hg^c) (Ideal.Quotient.mk P n₁)
      (Ideal.Quotient.mk P n₂) (Ideal.Quotient.mk P k)

theorem localExtension_periodic (n₁ n₂ m₁ m₂ k l : Eis)
    (h₁ : n₁-m₁∈P) (h₂ : n₂-m₂∈P) (hk : k-l∈P) :
    localExtension P hg c n₁ n₂ k=localExtension P hg c m₁ m₂ l := by
  have he₁ := Ideal.Quotient.eq.mpr h₁
  have he₂ := Ideal.Quotient.eq.mpr h₂
  have hek := Ideal.Quotient.eq.mpr hk
  have hm₁ : n₁∈P↔m₁∈P := by
    rw [←Ideal.Quotient.eq_zero_iff_mem,he₁,Ideal.Quotient.eq_zero_iff_mem]
  simp only [localExtension,hm₁,show n₂∈P↔m₂∈P by
    rw [←Ideal.Quotient.eq_zero_iff_mem,he₂,Ideal.Quotient.eq_zero_iff_mem],he₁,he₂,hek]

theorem localExtension_norm (hc : 1≤c) (n₁ n₂ k : Eis) :
    ‖localExtension P hg c n₁ n₂ k‖≤𝒩 P^c := by
  let : Fintype <| Eis⧸P := Fintype.ofFinite _
  let := Ideal.Quotient.field P
  unfold localExtension
  split_ifs with hn
  · simp
  have hh := finiteField_local_norm (actualSextic P hg^c) (Ideal.Quotient.mk P n₁)
    (Ideal.Quotient.mk P n₂) (Ideal.Quotient.mk P k) <| by
      by_contra hh
      push Not at hh
      exact hn ⟨Ideal.Quotient.eq_zero_iff_mem.mp hh.1,Ideal.Quotient.eq_zero_iff_mem.mp hh.2⟩
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ 𝒩 P^(c-1)*𝒩 P := by
      apply mul_le_mul_of_nonneg_left _ <| by positivity
      simpa only [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card] using hh
    _ = _ := by rw [←pow_succ,Nat.sub_add_cancel hc]

theorem primePower_common_extension (hc : 1≤c) [Fintype <| Eis⧸P^c] (n₁ n₂ k : Eis)
    (hn : n₁∉P ∨ n₂∉P) :
    fullCorrelation (Ideal.Quotient.mk _ n₂*·)
      (Ideal.Quotient.mk _ n₁*·)
      (primePowerRow P hg hc) (primePowerRow P hg hc) (Ideal.Quotient.mk _ k)=
      localExtension P hg c n₁ n₂ k := by
  let : Fintype <| Eis⧸P := Fintype.ofFinite _
  let := Ideal.Quotient.field P
  rw [localExtension,ite_eq_right <| by tauto]
  rcases hn with h₁|h₂
  · have hu : IsUnit <| Ideal.Quotient.mk (P^c) n₁ :=
      Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk P (by omega) |>.mpr
        <| isUnit_iff_ne_zero.mpr fun hz=>h₁ <| Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨u,hu⟩ := hu
    rw [←hu]
    unfold primePowerRow
    rw [primePower_localCorrelation]
    simp only [primePowerReduction,Ideal.Quotient.factor_mk,hu]
  · have hv : IsUnit <| Ideal.Quotient.mk (P^c) n₂ :=
      Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk P (by omega) |>.mpr
        <| isUnit_iff_ne_zero.mpr fun hz=>h₂ <| Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨v,hv⟩ := hv
    rw [←hv]
    unfold primePowerRow
    rw [fullCorrelation_reduction_unit_left _ <| primePowerReduction_surjective P hc,
      primePowerReduction_multiplicity,Nat.cast_pow]
    change (Ideal.absNorm P:ℂ)^(c-1)*localCorrelation (actualSextic P hg^c)
      (primePowerReduction P hc <| Ideal.Quotient.mk _ n₁) (primePowerReduction P hc v)
      (primePowerReduction P hc <| Ideal.Quotient.mk _ k)=_
    simp only [hv,primePowerReduction,Ideal.Quotient.factor_mk]

end
open CenteredMomentSupportedCorrelation CanonicalQuadraticSieve CanonicalRowCompletion
open ConcreteTraceCRT

section
variable (C : Eis) (hC : Supported ⟮C⟯)

def actualCommon (n₁ n₂ k : Eis) : ℂ := by
  letI := finite_quotient_span <| supported_element_ne_zero C hC
  letI : Fintype <| ResidueQ C := Fintype.ofFinite _
  exact fullCorrelation (fun x : ResidueQ C=>Ideal.Quotient.mk _ n₂*x)
    (fun y : ResidueQ C=>Ideal.Quotient.mk _ n₁*y)
    (supportedModulusCharacter C hC) (supportedModulusCharacter C hC) <| Ideal.Quotient.mk _ k

lemma actualCommon_parameter (n₁ n₂ a b k : Eis)
    (hab : a*n₁+b*n₂=1) :
    letI := finite_quotient_span <| supported_element_ne_zero C hC
    letI : Fintype <| ResidueQ C := Fintype.ofFinite _
    actualCommon C hC n₁ n₂ k=
      ∑t : ResidueQ C,
        supportedModulusCharacter C hC (Ideal.Quotient.mk _ (b*k)+Ideal.Quotient.mk _ n₁*t)*
          star (supportedModulusCharacter C hC <| Ideal.Quotient.mk _ (-a*k)+Ideal.Quotient.mk _ n₂*t) := by
  let := finite_quotient_span <| supported_element_ne_zero C hC
  let : Fintype <| ResidueQ C := Fintype.ofFinite _
  rw [actualCommon,fullCorrelation_bezout _ _ _ _ _ <| by rw [←map_mul,←map_mul,←map_add,hab,map_one]]
  rfl

end

theorem actual_common_lift_bezout (C n₁ n₂ a b k : Eis)
    (hC : Supported ⟮C⟯) (h₁ : Supported ⟮n₁⟯)
    (h₂ : Supported ⟮n₂⟯) (hab : a*n₁+b*n₂=1) :
    actualCorrelation (C*n₁) (C*n₂) (supported_mul_elements C n₁ hC h₁)
      (supported_mul_elements C n₂ hC h₂) (C*k)=
      idealRowHom (b*k) ⟮n₁⟯*star (idealRowHom (-a*k) ⟮n₂⟯)*
        actualCommon C hC n₁ n₂ k := by
  have hc := supported_element_ne_zero C hC
  have h₁n := supported_element_ne_zero n₁ h₁
  have h₂n := supported_element_ne_zero n₂ h₂
  let := finite_quotient_span hc
  let := finite_quotient_span <| mul_ne_zero hc h₁n
  let := finite_quotient_span <| mul_ne_zero hc h₂n
  let : Fintype <| ResidueQ C := Fintype.ofFinite _
  let : Fintype <| ResidueQ <| C*n₁ := Fintype.ofFinite _
  let : Fintype <| ResidueQ <| C*n₂ := Fintype.ofFinite _
  change fullModulusCorrelation (C*n₁) (C*n₂) _ _ (C*k)=_
  rw [fullModulusCorrelation_parameter C n₁ n₂ a b k hc h₁n hab,
    actualCommon_parameter C hC n₁ n₂ a b k hab,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [leftParam_mk,rightParam_mk,supportedModulusCharacter_mul C n₁ hC h₁,
    supportedModulusCharacter_mul C n₂ hC h₂]
  have hleft : idealRowHom (b*k+n₁*t) ⟮n₁⟯=idealRowHom (b*k) ⟮n₁⟯ := by
    apply idealRowHom_congr_mod
    exact Ideal.mem_span_singleton.mpr ⟨t,by ring⟩
  have hright : idealRowHom (-a*k+n₂*t) ⟮n₂⟯=idealRowHom (-a*k) ⟮n₂⟯ := by
    apply idealRowHom_congr_mod
    exact Ideal.mem_span_singleton.mpr ⟨t,by ring⟩
  simp only [←map_mul,←map_add]
  simp only [supportedModulusCharacter_mk,hleft,hright,star_mul]
  ring

lemma supported_bezout_inverse (n m a b : Eis) (hn : Supported ⟮n⟯)
    (hab : a*n+b*m=1) :
    idealRowHom b ⟮n⟯=star (idealRowHom m ⟮n⟯) := by
  have he : idealRowHom (b*m) ⟮n⟯=1 := by
    rw [←idealRowHom_one_supported ⟮n⟯ hn]
    apply idealRowHom_congr_mod
    apply Ideal.mem_span_singleton.mpr
    refine ⟨-a,?_⟩
    linear_combination hab
  rw [idealRowHom_argument_mul] at he
  let := finite_quotient_span <| supported_element_ne_zero n hn
  change supportedModulusCharacter n hn (Ideal.Quotient.mk _ b)=
    star (supportedModulusCharacter n hn <| Ideal.Quotient.mk _ m)
  rw [MulChar.star_apply',MulChar.inv_apply_eq_inv']
  exact eq_inv_of_mul_eq_one_left he

theorem actual_common_lift (C n₁ n₂ k : Eis)
    (hC : Supported ⟮C⟯) (h₁ : Supported ⟮n₁⟯)
    (h₂ : Supported ⟮n₂⟯)
    (hp₁ : ConcretePrimeRowBridge.goodLambda^2∣n₁-1)
    (hp₂ : ConcretePrimeRowBridge.goodLambda^2∣n₂-1) (hn : IsCoprime n₁ n₂) :
    actualCorrelation (C*n₁) (C*n₂) (supported_mul_elements C n₁ hC h₁)
      (supported_mul_elements C n₂ hC h₂) (C*k)=
      idealRowHom k ⟮n₁⟯*star (idealRowHom (-k) ⟮n₂⟯)*
        sexticReciprocityPhase n₁ n₂*actualCommon C hC n₁ n₂ k := by
  obtain ⟨a,b,hab⟩ := hn
  rw [actual_common_lift_bezout C n₁ n₂ a b k hC h₁ h₂ hab]
  have h₁b := supported_bezout_inverse n₁ n₂ a b h₁ hab
  have h₂a := supported_bezout_inverse n₂ n₁ b a h₂ <| by simpa only [add_comm] using hab
  rw [idealRowHom_argument_mul,show idealRowHom (-a*k) ⟮n₂⟯=
      idealRowHom a ⟮n₂⟯*idealRowHom (-k) ⟮n₂⟯ by
    rw [show -a*k=a*(-k) by ring,idealRowHom_argument_mul],h₁b,h₂a,star_mul,star_star]
  let := finite_quotient_span <| supported_element_ne_zero n₁ h₁
  let : Fintype <| ResidueQ n₁ := Fintype.ofFinite _
  have hphase := supported_opposite_phase n₁ n₂ h₁ h₂ hp₁ hp₂ ⟨a,b,hab⟩
  grind

end

section
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT ConcretePrimeRowBridge CanonicalQuadraticSieve
open CenteredMomentCorrelation CenteredMomentCanonical CenteredMomentSupportedCorrelation
variable {ι : Type*} [Fintype ι]

section
variable (P : ι→EisIdeal) [∀i,P i |>.IsMaximal] (hg : ∀i,goodLambda∉P i) (c : ι→ℕ)

def globalExtension (n₁ n₂ k : Eis) : ℂ :=
  ∏i,localExtension (P i) (hg i) (c i) n₁ n₂ k

lemma globalExtension_norm (hc : ∀i,1≤c i) (n₁ n₂ k : Eis) :
    ‖globalExtension P hg c n₁ n₂ k‖≤𝒩 (∏i,P i^c i) := by
  rw [globalExtension,norm_prod]
  exact le_of_le_of_eq (Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) fun i _=>localExtension_norm (P i) (hg i) (c i) (hc i) n₁ n₂ k) <| by simp

theorem globalExtension_periodic (n₁ n₂ m₁ m₂ k l : Eis)
    (h₁ : n₁-m₁∈∏i,P i) (h₂ : n₂-m₂∈∏i,P i) (hk : k-l∈∏i,P i) :
    globalExtension P hg c n₁ n₂ k=globalExtension P hg c m₁ m₂ l := by
  apply Finset.prod_congr rfl
  intro i hi
  have hle : (∏i,P i)≤P i := Ideal.prod_le_inf.trans <| Finset.inf_le <| Finset.mem_univ i
  exact localExtension_periodic (P i) (hg i) (c i) n₁ n₂ m₁ m₂ k l (hle h₁) (hle h₂) <| hle hk

theorem canonical_common_extension (hc : ∀i,1≤c i)
    (hcop : Pairwise <| Function.onFun IsCoprime P)
    [Fintype <| Eis⧸∏i,P i^c i] [∀i,Fintype <| Eis⧸P i^c i]
    (n₁ n₂ k : Eis) (hn : IsCoprime n₁ n₂) :
    fullCorrelation (Ideal.Quotient.mk _ n₂*·)
      (Ideal.Quotient.mk _ n₁*·)
      (canonicalCRTCharacter P hg c hc hcop) (canonicalCRTCharacter P hg c hc hcop)
      (Ideal.Quotient.mk _ k)=globalExtension P hg c n₁ n₂ k := by
  have hpc : Pairwise <| Function.onFun IsCoprime fun i => P i ^ c i := fun i j hij => hcop hij |>.pow
  have hprod : fullCorrelation (Ideal.Quotient.mk _ n₂*·)
      (Ideal.Quotient.mk _ n₁*·)
      (canonicalCRTCharacter P hg c hc hcop) (canonicalCRTCharacter P hg c hc hcop)
      (Ideal.Quotient.mk _ k) =
      ∏i,fullCorrelation (Ideal.Quotient.mk _ n₂*·)
        (Ideal.Quotient.mk _ n₁*·)
        (primePowerRow (P i) (hg i) <| hc i) (primePowerRow (P i) (hg i) <| hc i)
        (Ideal.Quotient.mk _ k) := by
    simpa only [IdealGaussCRT.quotientProdEquivPi_mk
      (fun i => P i ^ c i) hpc] using (canonicalCRTCorrelation P hg c hc hcop
        (Ideal.Quotient.mk _ n₁) (Ideal.Quotient.mk _ n₂) <| Ideal.Quotient.mk _ k)
  rw [hprod]
  apply Finset.prod_congr rfl
  intro i hi
  apply primePower_common_extension
  by_contra h
  push Not at h
  obtain ⟨a,b,hab⟩ := hn
  have hmem : (1:Eis)∈P i := by
    rw [←hab]
    exact P i |>.add_mem (P i |>.mul_mem_left a h.1) <| P i |>.mul_mem_left b h.2
  exact Ideal.IsMaximal.ne_top (I:=P i) inferInstance <| Ideal.eq_top_iff_one (P i) |>.mpr hmem

end

theorem actualCommon_eq_globalExtension (C : Eis) (hC : Supported ⟮C⟯)
    (P : ι→EisIdeal) [∀i,P i |>.IsMaximal] (hg : ∀i,goodLambda∉P i)
    (c : ι→ℕ) (hc : ∀i,1≤c i) (hcop : Pairwise <| Function.onFun IsCoprime P)
    (he : ⟮C⟯=∏i,P i^c i)
    [Fintype <| Eis⧸∏i,P i^c i] [∀i,Fintype <| Eis⧸P i^c i]
    (n₁ n₂ k : Eis) (hn : IsCoprime n₁ n₂) :
    actualCommon C hC n₁ n₂ k=globalExtension P hg c n₁ n₂ k := by
  let := finite_quotient_span <| supported_element_ne_zero C hC
  let : Fintype <| Eis⧸⟮C⟯ := Fintype.ofFinite _
  let e := Ideal.quotEquivOfEq he
  have hchar : (supportedModulusCharacter C hC : Eis⧸⟮C⟯→ℂ)=
      (fun x=>canonicalCRTCharacter P hg c hc hcop <| e x) := by
    funext x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [show e (Ideal.Quotient.mk _ x)=Ideal.Quotient.mk _ x from Ideal.quotEquivOfEq_mk he x,
      canonicalCRTCharacter_mk,supportedModulusCharacter_mk,he]
  rw [actualCommon,hchar,fullCorrelation_ringEquiv e]
  exact canonical_common_extension P hg c hc hcop n₁ n₂ k hn

end
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge CenteredMomentCorrelation
open CenteredMomentCanonical

section
variable (P : EisIdeal) [P.IsMaximal] (hg : goodLambda∉P) (hchar : ringChar (Eis⧸P)≠2)
include hchar

lemma actualSextic_power_nonprincipal (e : ℕ) (he : ¬6∣e) :
    actualSextic P hg^e≠1 := by
  intro h
  have hd := (orderOf_dvd_iff_pow_eq_one).mpr h
  rw [actualSextic_order_six P hg hchar] at hd
  exact he hd

theorem primePower_mean_zero
    (c e : ℕ) (hc : 1≤c) (he : ¬6∣e) [Fintype <| Eis⧸P^c] (d : Eis) :
    (∑x : Eis⧸P^c,(actualSextic P hg^e)
      (Ideal.Quotient.mk P d*primePowerReduction P hc x))=0 := by
  let : Fintype <| Eis⧸P := Fintype.ofFinite _
  simp_rw [map_mul]
  rw [←Finset.mul_sum,sum_reduction _ <| primePowerReduction_surjective P hc,
    MulChar.sum_eq_zero_of_ne_one <| actualSextic_power_nonprincipal P hg hchar e he,mul_zero,mul_zero]

end

variable (Q P : EisIdeal) [P.IsMaximal] (hg : goodLambda∉P) (hchar : ringChar (Eis⧸P)≠2) (c e : ℕ)
  (hc : 1≤c) (he : ¬6∣e) (hcop : IsCoprime Q <| P^c) [Fintype <| Eis⧸Q] [Fintype <| Eis⧸P^c]
  [Fintype <| Eis⧸Q*P^c]
include hchar hc he hcop

theorem crt_joint_mean_zero (F : (Eis⧸Q)→(Eis⧸Q*P^c)→ℂ) (d : Eis) :
    (∑x : Eis⧸Q*P^c,∑y : Eis⧸Q*P^c,
      (actualSextic P hg^e) (Ideal.Quotient.mk P d*
        primePowerReduction P hc ((Ideal.quotientMulEquivQuotientProd Q (P^c) hcop x).2))*
      F ((Ideal.quotientMulEquivQuotientProd Q (P^c) hcop x).1) y)=0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y hy
  let E := Ideal.quotientMulEquivQuotientProd Q (P^c) hcop
  have heq := E.toEquiv.sum_comp fun p : (Eis⧸Q)×(Eis⧸P^c)=>
    (actualSextic P hg^e) (Ideal.Quotient.mk P d*primePowerReduction P hc p.2)*F p.1 y
  change (∑x : Eis⧸Q*P^c,(actualSextic P hg^e)
    (Ideal.Quotient.mk P d*primePowerReduction P hc (E x).2)*F (E x).1 y)=0
  exact Eq.trans heq <| by
      rw [Fintype.sum_prod_type]
      simp_rw [←Finset.sum_mul,primePower_mean_zero P hg hchar c e hc he d,zero_mul]
      simp

theorem joint_mean_of_local_factor
    (F : Eis→Eis→ℂ) (hF : ∀x z y,x-z∈Q → F x y=F z y) (d : Eis) :
    (∑x : Eis⧸Q*P^c,∑y : Eis⧸Q*P^c,
      (actualSextic P hg^e) (Ideal.Quotient.mk P <| d*x.out)*F x.out y.out)=0 := by
  let E := Ideal.quotientMulEquivQuotientProd Q (P^c) hcop
  have hE (x : Eis⧸Q*P^c) : E x=(Ideal.Quotient.mk Q x.out,Ideal.Quotient.mk (P^c) x.out) := by
    conv_lhs => rw [←Ideal.Quotient.mk_out x]
    rfl
  have hf (x : Eis⧸Q*P^c) (y : Eis) : F x.out y=F (E x).1.out y := by
    apply hF
    apply Ideal.Quotient.eq.mp
    rw [Ideal.Quotient.mk_out,hE]
  have hp (x : Eis⧸Q*P^c) : Ideal.Quotient.mk P (d*x.out)=
      Ideal.Quotient.mk P d*primePowerReduction P hc (E x).2 := by
    rw [map_mul,hE]
    rfl
  convert (crt_joint_mean_zero Q P hg hchar c e hc he hcop
    (fun x y=>F x.out y.out) d) using 1
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [hp,hf]

end OAI.SevenEighths.ProbeGramCommon
