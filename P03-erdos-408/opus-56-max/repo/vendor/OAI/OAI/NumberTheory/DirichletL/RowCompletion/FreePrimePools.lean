module

public import OAI.NumberTheory.DirichletL.Eisenstein.ReflectionFibers

@[expose] public noncomputable section

namespace OAI

open AddChar Finset Complex ActualEisensteinCubic NumberField UniqueFactorizationMonoid Set

open scoped Classical

namespace CanonicalRowCompletion

section

open CompletedGauss CanonicalQuadraticSieve

def freePrimePool (lengthScale Q0:Ideal Eis)  :=
  (CompletedGauss.primeSupport lengthScale).filter (fun P=>¬Q0≤P)

theorem freePrimePool_eq_residual_union (lengthScale I Q Q0:Ideal Eis)
    (hI:I≠0) (hQ:Q≠0)
    (hbad:∀P∈fixedBadPrimes,P∣Q)
    (hcop:IsCoprime Q0 (rowResidualPart I Q))
    (hs:CompletedGauss.primeSupport lengthScale=
      (CompletedGauss.primeSupport (I*Q)).filter
        (fun P=>lambda∉P ∧ ringChar (Eis⧸P)≠2)) :
    freePrimePool lengthScale Q0=
      CompletedGauss.primeSupport (rowResidualPart I Q) ∪ FreeReflection.pool I Q Q0 := by
  have hk:=rowResidualPart_admissible I Q hbad
  ext P
  constructor
  · intro hP
    obtain ⟨hL,hfree⟩:=Finset.mem_filter.mp hP
    rw [hs] at hL
    obtain ⟨hprod,hgood,hodd⟩:=Finset.mem_filter.mp hL
    by_cases hr:P∣rowResidualPart I Q
    · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
        ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hk.1).mpr ⟨prime_of_normalized_factor P (Multiset.mem_toFinset.mp hprod),hr⟩))
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_filter.mpr ⟨hprod,hgood,hodd,hr⟩,hfree⟩
  · intro hP
    rcases Finset.mem_union.mp hP with hr|ht
    · have hfactor:=Multiset.mem_toFinset.mp hr
      have hp := prime_of_normalized_factor P hfactor
      apply Finset.mem_filter.mpr
      refine ⟨?_,by
          intro hQP
          exact hp.not_isUnit (hcop.isUnit_of_dvd'
            (Ideal.dvd_iff_le.mpr hQP) (dvd_of_mem_normalizedFactors hfactor))⟩
      rw [hs]
      apply Finset.mem_filter.mpr
      exact ⟨Multiset.mem_toFinset.mpr ((UniqueFactorizationMonoid.mem_normalizedFactors_iff (mul_ne_zero hI hQ)).mpr
        ⟨hp,dvd_mul_of_dvd_left (dvd_of_mem_normalizedFactors (rowResidualPart_prime_exponent I Q P hfactor).1) Q⟩),hk.2.2 P hfactor⟩
    · obtain ⟨hpool,hfree⟩:=Finset.mem_filter.mp ht
      obtain ⟨hprod,hgood,hodd,_⟩:=Finset.mem_filter.mp hpool
      apply Finset.mem_filter.mpr
      grind

def primeUnionToFree (lengthScale Q0 k:Ideal Eis) (T:Finset (Ideal Eis))
    (hs:freePrimePool lengthScale Q0=CompletedGauss.primeSupport k∪T) :
    PrimeIndex k ⊕ T → FreePrimeIndex lengthScale Q0 := fun P=>by
  have hm:(Sum.elim Subtype.val Subtype.val P)∈freePrimePool lengthScale Q0:=by
    grind
  exact ⟨⟨Sum.elim Subtype.val Subtype.val P,(Finset.mem_filter.mp hm).1⟩,
    (Finset.mem_filter.mp hm).2⟩

noncomputable def primeUnionEquiv (lengthScale Q0 k:Ideal Eis) (T:Finset (Ideal Eis))
    (hs:freePrimePool lengthScale Q0=CompletedGauss.primeSupport k∪T)
    (hd:Disjoint (CompletedGauss.primeSupport k) T) :
    PrimeIndex k⊕T ≃ FreePrimeIndex lengthScale Q0 :=
  Equiv.ofBijective (primeUnionToFree lengthScale Q0 k T hs) (by
      constructor
      · intro P R he
        have hv:=congrArg (fun S=>S.val.val) he
        change Sum.elim Subtype.val Subtype.val P=Sum.elim Subtype.val Subtype.val R at hv
        cases P with
        | inl P=>cases R with
          | inl R=>grind
          | inr R=>
            change P.val=R.val at hv
            exact (Finset.disjoint_left.mp hd P.property (hv.symm ▸ R.property)).elim
        | inr P=>cases R with
          | inl R=>
            change P.val=R.val at hv
            exact (Finset.disjoint_left.mp hd R.property (hv ▸ P.property)).elim
          | inr R=>grind
      · intro P
        rcases Finset.mem_union.mp (by
            rw [←hs]
            exact Finset.mem_filter.mpr ⟨P.val.property,P.property⟩) with hl|hr
        · exact ⟨Sum.inl ⟨P.val.val,hl⟩,Subtype.ext (Subtype.ext rfl)⟩
        · exact ⟨Sum.inr ⟨P.val.val,hr⟩,Subtype.ext (Subtype.ext rfl)⟩)

end

section

open CompletedGauss CanonicalQuadraticSieve

variable (I F Q0:Ideal Eis) (hI:I≠0) (hF:Squarefree F)
    (m f z:Eis) (hm0:m≠0) (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I)
    (um:Eisˣ) (am bm:ℕ) (g:Eis) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:Eis)^bm*g)
    (u:Eisˣ) (a b:ℕ) (r:Eis) (hr:Supported (Ideal.span {r}))
    (hx:f^4*z=u.val*lambda^a*(2:Eis)^b*r)
    (hbad:∀P∈fixedBadPrimes,P∣Ideal.span {m}*F)
    (hcop:IsCoprime Q0 (rowResidualPart I (Ideal.span {m}*F)))

include I F Q0 hI hF m f z hm0 hf hz um am bm g hg hm u a b r hr hx hbad hcop

noncomputable def goodMaskFreePrimeEquiv :
    PrimeIndex (rowResidualPart I (Ideal.span {m}*F)) ⊕ FreeReflection.pool I (Ideal.span {m}*F) Q0 ≃
      FreePrimeIndex (goodMaskMovingIdeal g r) Q0 :=
  primeUnionEquiv _ _ _ _
    (by
        apply freePrimePool_eq_residual_union _ _ _ _ hI
          (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hm0) hF.ne_zero) hbad hcop
        exact show IdealMobiusDivisorSum.primeSupport (goodMaskMovingIdeal g r)= (IdealMobiusDivisorSum.primeSupport (I*(Ideal.span {m}*F))).filter (fun P=>lambda∉P ∧ ringChar (Eis⧸P)≠2) by
            have hF := hF.ne_zero
            have hs:=goodMaskMovingIdeal_supported g r hg hr
            have hprod:=mul_ne_zero hI (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hm0) hF)
            ext P
            simp only [IdealMobiusDivisorSum.primeSupport,Finset.mem_filter,Multiset.mem_toFinset]
            constructor
            · intro hP
              obtain ⟨hmax,hgood,hodd⟩:=supported_factors_good _ hs P hP
              let:P.IsMaximal:=hmax
              exact ⟨(UniqueFactorizationMonoid.mem_normalizedFactors_iff hprod).mpr ⟨prime_of_normalized_factor P hP,
                (goodMaskMovingIdeal_dvd_iff I F hI hF m f z hm0 hf hz um am bm g hg hm
                  u a b r hr hx P hgood hodd).mp (((UniqueFactorizationMonoid.mem_normalizedFactors_iff hs.1).mp hP).2)⟩,hgood,hodd⟩
            · rintro ⟨hP,hgood,hodd⟩
              have hp := prime_of_normalized_factor P hP
              let:P.IsMaximal:=(Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
              exact (UniqueFactorizationMonoid.mem_normalizedFactors_iff hs.1).mpr ⟨hp,
                (goodMaskMovingIdeal_dvd_iff I F hI hF m f z hm0 hf hz um am bm g hg hm
                  u a b r hr hx P hgood hodd).mpr (((UniqueFactorizationMonoid.mem_normalizedFactors_iff hprod).mp hP).2)⟩)
    (by
        apply Finset.disjoint_left.mpr
        intro P hP ht
        exact FreeReflection.pool_nonresidual I (Ideal.span {m}*F) Q0 ⟨P,ht⟩
          (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)))

lemma goodMaskFreePrimeEquiv_nonresidual_exponent
    (P) :
    (normalizedFactors (goodMaskMovingIdeal g r)).count
      (goodMaskFreePrimeEquiv I F Q0 hI hF m f z hm0 hf hz um am bm g hg hm u a b r hr hx hbad hcop
        (Sum.inr P)).val.val%6=completedLocalExponent I F P.val := by
  let:P.val.IsMaximal:=FreeReflection.pool_maximal I (Ideal.span {m}*F) Q0 P
  exact goodMaskMovingIdeal_exponent I F hI hF m f z hf hz um am bm g hg hm u a b r hr hx P.val
    (FreeReflection.pool_good I (Ideal.span {m}*F) Q0 P)
    (FreeReflection.pool_odd I (Ideal.span {m}*F) Q0 P)

end

section

variable {α β γ:Type*} [Fintype α] [Fintype β] [Fintype γ]

variable (e : α⊕β ≃ γ) (A : Finset γ)

def optionalPrimeActive  :=
  Finset.univ.filter (fun b=>e (Sum.inr b)∈A)

omit [Fintype α] [Fintype γ] in
lemma mem_optionalPrimeActive (b) :
    b∈optionalPrimeActive e A ↔ e (Sum.inr b)∈A := by
  simp only [optionalPrimeActive,Finset.mem_filter,Finset.mem_univ,true_and]

variable (hA : ∀a:α,e (Sum.inl a)∈A)

def activePrimeUnionMap : α⊕optionalPrimeActive e A → A :=
  Sum.elim (fun a=>⟨e (Sum.inl a),hA a⟩)
    (fun b=>⟨e (Sum.inr b.val),(mem_optionalPrimeActive e A b.val).mp b.property⟩)

noncomputable def activePrimeUnionEquiv : α⊕optionalPrimeActive e A ≃ A :=
  Equiv.ofBijective (activePrimeUnionMap e A hA) (by
      constructor
      · intro x y hxy
        have hv:=congrArg Subtype.val hxy
        cases x with
        | inl x=>cases y with
          | inl y=>exact congrArg Sum.inl (Sum.inl.inj (e.injective hv))
          | inr y=>cases e.injective hv
        | inr x=>cases y with
          | inl y=>cases e.injective hv
          | inr y=>exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (e.injective hv)))
      · intro a
        obtain ⟨x,hx⟩:=e.surjective a.val
        cases x with
        | inl x=>exact ⟨Sum.inl x,Subtype.ext hx⟩
        | inr x=>
          exact ⟨Sum.inr ⟨x,(mem_optionalPrimeActive e A x).mpr (hx.symm ▸ a.property)⟩,Subtype.ext hx⟩)

end

section

open CompletedGauss CanonicalQuadraticSieve

def nonresidualPoolEquiv (R I Q Q0:Ideal Eis) (hR:R≠0) (hI:I≠0) (hQ:Q≠0)
    (hA:rowPowerfulPart R=rowPowerfulPart I)
    (hT:rowMaskPart R Q=rowMaskPart I Q) :
    FreeReflection.pool R Q Q0 ≃ FreeReflection.pool I Q Q0 := by
  have he:=show OAI.CompletedGauss.FreeReflection.pool R Q Q0=OAI.CompletedGauss.FreeReflection.pool I Q Q0 by
      unfold OAI.CompletedGauss.FreeReflection.pool
      rw [(show completedReflectionPool R Q=completedReflectionPool I Q by
          ext P
          rw [mem_completedReflectionPool R Q P hR hQ,mem_completedReflectionPool I Q P hI hQ]
          constructor
          · rintro ⟨hP,hdiv,hgood,hodd,hres⟩
            obtain ⟨hdivJ,hresJ,_⟩:=nonresidual_prime_transport R I 1 Q P hR hI hP hA hT hdiv hres
            grind
          · rintro ⟨hP,hdiv,hgood,hodd,hres⟩
            obtain ⟨hdivI,hresI,_⟩:=nonresidual_prime_transport I R 1 Q P hI hR hP hA.symm hT.symm hdiv hres
            grind)]
  exact {
    toFun:=fun P=>⟨P.val,he ▸ P.property⟩
    invFun:=fun P=>⟨P.val,he.symm ▸ P.property⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }

lemma nonresidualPoolEquiv_exponent (R I F Q Q0:Ideal Eis) (hR:R≠0) (hI:I≠0) (hQ:Q≠0)
    (hA:rowPowerfulPart R=rowPowerfulPart I) (hT:rowMaskPart R Q=rowMaskPart I Q)
    (P) :
    completedLocalExponent I F (nonresidualPoolEquiv R I Q Q0 hR hI hQ hA hT P).val=
      completedLocalExponent R F P.val :=
  (completedReflectionPool_exponent_eq R I F Q hR hI hQ hA hT
    ⟨P.val,FreeReflection.pool_subset R Q Q0 P.property⟩).symm

variable (R I F Q0:Ideal Eis) (hR:R≠0) (hI:I≠0) (hF:Squarefree F)
    (m f z:Eis) (hm0:m≠0) (hf:Ideal.span {f}=F) (hz:Ideal.span {z}=I)
    (um:Eisˣ) (am bm:ℕ) (g:Eis) (hg:Supported (Ideal.span {g}))
    (hm:m=um.val*lambda^am*(2:Eis)^bm*g)
    (u:Eisˣ) (a b:ℕ) (r:Eis) (hr:Supported (Ideal.span {r}))
    (hx:f^4*z=u.val*lambda^a*(2:Eis)^b*r)
    (hbad:∀P∈fixedBadPrimes,P∣Ideal.span {m}*F)
    (hcop:IsCoprime Q0 (rowResidualPart I (Ideal.span {m}*F)))
    (hA:rowPowerfulPart R=rowPowerfulPart I)
    (hT:rowMaskPart R (Ideal.span {m}*F)=rowMaskPart I (Ideal.span {m}*F))

include R I F Q0 hR hI hF m f z hm0 hf hz um am bm g hg hm u a b r hr hx hbad hcop hA hT

noncomputable def goodMaskFreePrimeFiberEquiv  :=
  (Equiv.sumCongr (Equiv.refl _)
    (nonresidualPoolEquiv R I (Ideal.span {m}*F) Q0 hR hI
      (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hm0) hF.ne_zero) hA hT)).trans
    (goodMaskFreePrimeEquiv I F Q0 hI hF m f z hm0 hf hz um am bm g hg hm u a b r hr hx hbad hcop)

theorem goodMaskFreePrimeFiberEquiv_exponent
    (P) :
    (normalizedFactors (goodMaskMovingIdeal g r)).count
      (goodMaskFreePrimeFiberEquiv R I F Q0 hR hI hF m f z hm0 hf hz um am bm g hg hm u a b r hr hx
        hbad hcop hA hT P).val.val%6=
      Sum.elim (fun _=>1) (fun S=>completedLocalExponent R F S.val) P := by
  cases P with
  | inl P=>
    change (normalizedFactors (goodMaskMovingIdeal g r)).count P.val%6=1
    have hp:=(rowResidualPart_admissible I (Ideal.span {m}*F) hbad).2.2
      P.val (Multiset.mem_toFinset.mp P.property)
    rw [goodMaskMovingIdeal_exponent I F hI hF m f z hf hz um am bm g hg hm u a b r hr hx P.val hp.1 hp.2]
    have h:=rowResidualPart_prime_exponent I (Ideal.span {m} * F) P.val (Multiset.mem_toFinset.mp P.property)
    simp only [completedLocalExponent,h.2.1,ite_eq_right (show ¬P.val∣F from fun hd=>h.2.2 (hd.trans (dvd_mul_left F (Ideal.span {m})))),mul_zero,add_zero,Nat.reduceMod]
  | inr P=>
    exact (goodMaskFreePrimeEquiv_nonresidual_exponent I F Q0 hI hF m f z hm0 hf hz
      um am bm g hg hm u a b r hr hx hbad hcop
      _).trans
      (nonresidualPoolEquiv_exponent R I F _ Q0 hR hI
        _ hA hT P)
