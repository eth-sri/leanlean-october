module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowReflection
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowError

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentEnergyReferenceLowReflectionError

open HeckeFamily HeckeDyadic CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentEnergyReferenceLowBands CenteredMomentEnergyReferenceState CenteredMomentNaturalRowSource CenteredMomentNaturalFixedRaySource CenteredMomentPrimeSlot CenteredMomentFiniteProfileExceptional QuadraticInitialBound CenteredMomentOriginalRadialComparison CenteredMomentCommonMaskExpansion CenteredMomentCommonMaskEnergy CenteredMomentAllocatedNaturalRadial

local notation "O"=>HeckeFamily.O

variable {α:Type*}[Fintype α][DecidableEq α]

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

open CenteredMomentEnergyReferenceLowError

theorem reference_from_low_with_error
    (Fmax)(Wslot)(aslot bslot lo hi)
    (haslot:0<aslot)(hsSlot:Function.support Wslot⊆Set.Icc aslot bslot)(hcSlot:Continuous Wslot)
    (a b bΦ epsilon xi saving Lreflect:ℝ)
    (ha:0<a)(hlo:a≤1/4)(hhi:1≤b)(hbΦ:0<bΦ)(hepsilon:0<epsilon)(hxi:0<xi)
    (B)(hB:2≤B)(degree)(S):
    ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃Dchild:ℝ,0<Dchild ∧
    ∃nlong:ℕ,∃Slong:Finset (ℕ×ℕ),∃C D:ℝ,0<C ∧ 0<D ∧
      ∀ᶠ Z:ℝ in atTop,1<Z ∧
      ∀(Bmask L Lslot Mcap ε κ:ℝ)
        (η₀:Character)(Q:Ideal O)(K:ℝ),0≤K →
      PositiveLowAt (α:=α) M H hH Wslot bslot a b bΦ Bmask L Lslot lo hi
        Mcap ε κ Z η₀ Q degree S K →
      0≤Bmask →
      ∀(F:Finset α),F⊆Fmax → ∀(θ:α→RayQuotient.Characters M H)(w σ freq:α→ℝ)(t height:ℝ),
      (∀i,0≤w i) → (∀i,w i≤Lslot) → (∀i,lo≤σ i) → (∀i,σ i≤hi) →
      0≤height → (∀i,|freq i|≤height) →
      ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=internalQ Q η₀ → s.width≤Mcap →
      ∀(Wlong Wshort:𝓢(ℝ,ℂ)),
      Function.support (Wlong:ℝ→ℂ)⊆Set.Icc a b →
      Function.support (Wshort:ℝ→ℂ)⊆Set.Icc a b →
      ∀(along bshort:ℝ),s.width≤Lreflect+along →
      max 0 (s.width-along+xi)≤L → bshort≤L →
      max 0 (s.width-along+xi)+length Z (Z^bshort)+6*κ* ∑i∈F,w i ≤s.width →
      max 0 (s.width-along+xi)+length Z (Z^bshort)+ ∑i∈F,w i ≤5*s.width/6 →
      let E:=K*diagonalControl s.radial.profile*Dchild* sourceControl T Wshort ^2*
        (1+|t|+height)^(degree+2*n)*Z^(s.width+ε);
      let β:=fun i I=>heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I*
        HeckePrimeAnnular.annularWeight Wslot (Z^ w i) (σ i) (freq i) I) t I;
      radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false Wlong (Z^along) 0 t *
        polynomial (naturalCharacter s.character z) false Wshort (Z^bshort) 0 t *
        ∏i∈F,naturalSlot (naturalCharacter s.character z) (primePool M H bslot (Z^ w i)) (β i) (Z^ w i))
        (effectiveState s).radial.keep s.radial.profile s.radial.scale ≤
        C* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^epsilon *
          sourceControl Slong Wlong ^2*(1+‖t‖)^(2*nlong)*
          (1+2*(max 0 (s.width-along+xi)*Real.log Z))*E +
        D* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^(2*epsilon)*
          sourceControl Slong Wlong ^2*(1+‖t‖)^(2*nlong)*Z^(-2*saving)*
          (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) Wshort ^2*
            diagonalControl s.radial.profile*max 1 s.radial.scale* Z^bshort *∏i∈F,Z^ w i :=by
  obtain ⟨Cerr,hCerr,herr⟩:=relative_slot_error Fmax Wslot aslot bslot lo hi b haslot hsSlot hcSlot
  obtain ⟨n,T,Dchild,hDc,nlong,Slong,C,D,hC,hD,href⟩:=show ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃Dchild:ℝ,0<Dchild ∧ ∃nlong:ℕ,∃Slong:Finset (ℕ×ℕ),∃C D:ℝ,0<C ∧ 0<D ∧ ∀ᶠ Z:ℝ in atTop,1<Z ∧ ∀(Wslot:ℝ→ℂ)(bslot Bmask L Lslot lo hi Mcap ε κ:ℝ) (η₀:Character)(Q:Ideal O)(K:ℝ),0≤K → PositiveLowAt (α:=α) M H hH Wslot bslot a b bΦ Bmask L Lslot lo hi Mcap ε κ Z η₀ Q degree S K → 0≤Bmask → ∀(F:Finset α)(θ:α→RayQuotient.Characters M H)(w σ freq:α→ℝ)(t height:ℝ), (∀i,0≤w i) → (∀i,w i≤Lslot) → (∀i,lo≤σ i) → (∀i,σ i≤hi) → 0≤height → (∀i,|freq i|≤height) → ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=internalQ Q η₀ → s.width≤Mcap → ∀(Wlong Wshort:𝓢(ℝ,ℂ)), Function.support (Wlong:ℝ→ℂ)⊆Set.Icc a b → Function.support (Wshort:ℝ→ℂ)⊆Set.Icc a b → ∀(along bshort:ℝ),s.width≤Lreflect+along → max 0 (s.width-along+xi)≤L → bshort≤L → max 0 (s.width-along+xi)+length Z (Z^bshort)+6*κ* ∑i∈F,w i ≤s.width → max 0 (s.width-along+xi)+length Z (Z^bshort)+ ∑i∈F,w i ≤5*s.width/6 → let E:=K*diagonalControl s.radial.profile*Dchild* sourceControl T Wshort ^2* (1+|t|+height)^(degree+2*n)*Z^(s.width+ε); let β:=fun i I=>heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight Wslot (Z^ w i) (σ i) (freq i) I) t I; radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false Wlong (Z^along) 0 t * polynomial (naturalCharacter s.character z) false Wshort (Z^bshort) 0 t * ∏i∈F,naturalSlot (naturalCharacter s.character z) (primePool M H bslot (Z^ w i)) (β i) (Z^ w i)) (effectiveState s).radial.keep s.radial.profile s.radial.scale ≤ C* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^epsilon * sourceControl Slong Wlong ^2*(1+‖t‖)^(2*nlong)* (1+2*(max 0 (s.width-along+xi)*Real.log Z))*E + D* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^(2*epsilon)* sourceControl Slong Wlong ^2*(1+‖t‖)^(2*nlong)*Z^(-2*saving)* radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false Wshort (Z^bshort) 0 t * ∏i∈F,naturalSlot (naturalCharacter s.character z) (primePool M H bslot (Z^ w i)) (β i) (Z^ w i)) (effectiveState s).radial.keep s.radial.profile s.radial.scale by
      obtain ⟨n,T,Dchild,hDc,hchild⟩:=show ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃D:ℝ,0<D ∧ ∀(Wslot:ℝ→ℂ)(bslot bΦ Bmask L Lslot lo hi Mcap ε κ Z:ℝ) (η₀:Character)(Q:Ideal O)(C:ℝ)(_hC:0≤C) (_hlow:PositiveLowAt (α:=α) M H hH Wslot bslot a b bΦ Bmask L Lslot lo hi Mcap ε κ Z η₀ Q degree S C) (_hB:0≤Bmask) (F:Finset α)(θ:α→RayQuotient.Characters M H)(w σ freq:α→ℝ)(t height:ℝ) (_hw:∀i,0≤w i)(_hwL:∀i,w i≤Lslot)(_hσlo:∀i,lo≤σ i)(_hσhi:∀i,σ i≤hi) (_hheight:0≤height)(_hfreq:∀i,|freq i|≤height) (s:NaturalState Z Bmask bΦ)(_hQ:s.fixedModulus=internalQ Q η₀)(_hs:s.width≤Mcap) (Wshort:𝓢(ℝ,ℂ))(_hsW:Function.support (Wshort:ℝ→ℂ)⊆Set.Icc a b) (j k:Fin 2)(v X₁ X₂:ℝ)(_hX₁:0<X₁)(_hX₂:0<X₂)(_hc₁:X₁≤Z^L)(_hc₂:X₂≤Z^L) (_hcapacity:length Z X₁+length Z X₂+6*κ* ∑i∈F,w i ≤s.width) (_hsmall:length Z X₁+length Z X₂+ ∑i∈F,w i ≤5*s.width/6), radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false (OAI.SevenEighths.CenteredMomentScaleSupremum.scaleTest (fun y:ℝ=>(OAI.SevenEighths.CenteredMomentSectorLocalization.annulus y:ℂ)) j) X₁ 0 (-2*Real.pi*v)* polynomial (naturalCharacter s.character z) false (OAI.SevenEighths.CenteredMomentScaleSupremum.scaleTest Wshort k) X₂ 0 t * ∏i∈F,naturalSlot (naturalCharacter s.character z) (primePool M H bslot (Z^ w i)) (heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight Wslot (Z^ w i) (σ i) (freq i) I) t) (Z^ w i)) (effectiveState s).radial.keep s.radial.profile s.radial.scale≤ C*diagonalControl s.radial.profile*D* sourceControl T Wshort ^2* (1+|t|+height)^(degree+2*n)*Z^(s.width+ε) *(1+‖v‖)^(2*n) by
          obtain ⟨n,T,D,hD,hd⟩:=OAI.SevenEighths.CenteredMomentEnergyReferenceLowControl.reflected_child_control a b ha hlo hhi S degree
          refine ⟨n,T,D,hD,?_⟩
          intro Wslot bslot bΦ Bmask L Lslot lo hi Mcap ε κ Z η₀ Q C hC hlow hB
            F θ w σ freq t height hw hwL hσlo hσhi hheight hfreq s hQ hs Wshort hsW
            j k v X₁ X₂ hX₁ hX₂ hc₁ hc₂ hcapacity hsmall
          have hb:=hd Wshort hsW j k v t height hheight
          have hp:0≤C*diagonalControl s.radial.profile:=mul_nonneg hC (by
            unfold diagonalControl
            positivity)
          linarith [OAI.SevenEighths.CenteredMomentEnergyReferenceLowChild.reflected_child_from_low M H hH Wslot bslot a b bΦ Bmask L Lslot lo hi Mcap ε κ Z η₀ Q degree S C hlow hB ha hlo hhi F θ w σ freq t height hw hwL hσlo hσhi hheight hfreq s hQ hs Wshort hsW j k v X₁ X₂ hX₁ hX₂ hc₁ hc₂ hcapacity hsmall, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hp) (show 0≤Z^(s.width+ε) from (Real.rpow_pos_of_pos (zero_lt_one.trans_le s.base_ge_one) _).le)]
      obtain ⟨nlong,Slong,C,D,hC,hD,href⟩:=OAI.SevenEighths.CenteredMomentEnergyReferenceHomogeneous.natural_reference_reflection_homogeneous
        a b bΦ epsilon xi saving Lreflect ha (by linarith) hbΦ hepsilon hxi B n hB
      refine ⟨n,T,Dchild,hDc,nlong,Slong,C,D,hC,hD,?_⟩
      filter_upwards [href] with Z hZ
      refine ⟨hZ.1,?_⟩
      intro Wslot bslot Bmask L Lslot lo hi Mcap ε κ η₀ Q K hK hlow hBmask
        F θ w σ freq t height hw hwL hσlo hσhi hheight hfreq s hQ hs
        Wlong Wshort hsLong hsShort along bshort hlength hL hbshort hcapacity hsmall
      dsimp only
      apply hZ.2 Bmask s Wlong Wshort hsLong hsShort α F
        (fun i=>primePool M H bslot (Z^ w i))
        (fun i=>heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I*
          HeckePrimeAnnular.annularWeight Wslot (Z^ w i) (σ i) (freq i) I) t)
        (fun i=>Z^ w i) t along bshort _ hlength
      · have hz:0<Z:=zero_lt_one.trans hZ.1
        have hd:0≤diagonalControl s.radial.profile:=by unfold diagonalControl; positivity
        positivity
      · intro v j k x hx
        have hwindow:=OAI.SevenEighths.CenteredMomentEnergyReferenceLowWindow.reflection_window_length Z (max 0 (s.width-along+xi)) x hZ.1 (le_max_left _ _) hx
        exact hchild Wslot bslot bΦ Bmask L Lslot lo hi Mcap ε κ Z η₀ Q K hK hlow hBmask
          F θ w σ freq t height hw hwL hσlo hσhi hheight hfreq s hQ hs Wshort hsShort
          j k v _ _ (Real.exp_pos _) (Real.rpow_pos_of_pos (zero_lt_one.trans hZ.1) _)
          (hwindow.2.trans (Real.rpow_le_rpow_of_exponent_le hZ.1.le hL))
          (Real.rpow_le_rpow_of_exponent_le hZ.1.le hbshort)
          (by linarith) (by linarith)
  refine ⟨n,T,Dchild,hDc,nlong,Slong,C,D*Cerr,hC,mul_pos hD hCerr,?_⟩
  filter_upwards [href] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro Bmask L Lslot Mcap ε κ η₀ Q K hK hlow hBmask
    F hF θ w σ freq t height hw hwL hσlo hσhi hheight hfreq s hQ hs
    Wlong Wshort hsLong hsShort along bshort hlength hL hbshort hcapacity hsmall
  dsimp only
  have hh:=hZ.2 Wslot bslot Bmask L Lslot lo hi Mcap ε κ η₀ Q K hK hlow hBmask
    F θ w σ freq t height hw hwL hσlo hσhi hheight hfreq s hQ hs
    Wlong Wshort hsLong hsShort along bshort hlength hL hbshort hcapacity hsmall
  have he:=herr F hF Wshort (fun x hx=>(hsShort hx).2)
    (naturalCharacter s.character) (fun i=>relativeCharacter M H hH η₀ (θ i))
    (fun i=>primePool M H bslot (Z^ w i)) (fun i=>Z^ w i) σ freq t
    (Z^bshort) s.radial.scale s.radial.profile (effectiveState s).radial.keep
    (Real.rpow_pos_of_pos (zero_lt_one.trans hZ.1) _) s.radial.scale_pos
    (fun i _=>Real.rpow_pos_of_pos (zero_lt_one.trans hZ.1) _)
    (fun i _=>hσlo i) (fun i _=>hσhi i)
    (fun i _ I hI=>(Finset.mem_filter.mp hI).2.1) s.radial.nonneg
  have hZpos:0<Z:=zero_lt_one.trans hZ.1
  apply hh.trans
  apply add_le_add le_rfl
  convert mul_le_mul_of_nonneg_left he (show 0≤D* max 1 (fixedConductorFactor*bΦ*Z^s.width) ^(2*epsilon)* sourceControl Slong Wlong ^2*(1+‖t‖)^(2*nlong)*Z^(-2*saving) by positivity) using 1 ; ring
