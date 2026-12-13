module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceDivisors
public import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceAllocatedErrorMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceHomogeneous
open scoped Classical SchwartzMap ContDiff
open Filter HeckeFamily HeckeDyadic CenteredMomentEnergyState CenteredMomentEnergyReferenceState
open CenteredMomentAllocatedNaturalRadial CenteredMomentNaturalRowSource
open CenteredMomentOriginalRadialComparison CenteredMomentCommonMaskExpansion
open CenteredMomentScaleSupremum CenteredMomentSectorLocalization CenteredMomentLattice
open CenteredMomentEnergyReferenceReflection CenteredMomentFiniteProfileExceptional

theorem natural_reference_reflection_homogeneous (a b bΦ epsilon xi saving L:ℝ)
    (ha:0<a)(hb:0≤b)(hbΦ:0<bΦ)(hepsilon:0<epsilon)(hxi:0<xi)
    (B J:ℕ)(hB:2≤B):
    ∃n:ℕ,∃S:Finset (ℕ×ℕ),∃C D:ℝ,0<C ∧ 0<D ∧
      ∀ᶠ Z:ℝ in atTop,1<Z ∧
      ∀(Bmask:ℝ)(s:NaturalState Z Bmask bΦ)
        (Wlong Wshort:𝒮ℂ),
      Function.support (Wlong:ℝ→ℂ)⊆Set.Icc a b →
      Function.support (Wshort:ℝ→ℂ)⊆Set.Icc a b →
      ∀(α:Type*)(F:Finset α)(pool:α→HeckeIdeals)
        (β:α→HeckeIdeal→ℂ)(P:α→ℝ)(t along bshort E:ℝ),
      s.width≤L+along → 0≤E →
      (∀v:ℝ,∀j k:Fin 2,∀x∈Set.Icc 0 <| max 0 (s.width-along+xi)*Real.log Z,
        radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false
          (scaleTest (fun y:ℝ=>(annulus y:ℂ)) j) (Real.exp x) 0 (-2*Real.pi*v)*
          polynomial (naturalCharacter s.character z) false (scaleTest Wshort k)
            (Z^bshort) 0 t *
          ∏i∈F,naturalSlot (naturalCharacter s.character z) (pool i) (β i) (P i))
          (effectiveState s).radial.keep s.radial.profile s.radial.scale
          ≤E*(1+‖v‖)^(2*J)) →
      radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false Wlong
          (Z^along) 0 t *
          polynomial (naturalCharacter s.character z) false Wshort (Z^bshort) 0 t *
          ∏i∈F,naturalSlot (naturalCharacter s.character z) (pool i) (β i) (P i))
          (effectiveState s).radial.keep s.radial.profile s.radial.scale ≤
        C*(max 1 <| (fixedConductorFactor:ℝ)*bΦ*Z^s.width)^epsilon *
          (S.sup (schwartzSeminormFamily ℝ ℝ ℂ) Wlong)^2*(1+‖t‖)^(2*n)*
          (1+2*(max 0 (s.width-along+xi)*Real.log Z))*E +
        D*(max 1 <| (fixedConductorFactor:ℝ)*bΦ*Z^s.width)^(2*epsilon)*
          (S.sup (schwartzSeminormFamily ℝ ℝ ℂ) Wlong)^2*(1+‖t‖)^(2*n)*Z^(-2*saving)*
          radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false Wshort
            (Z^bshort) 0 t *
            ∏i∈F,naturalSlot (naturalCharacter s.character z) (pool i) (β i) (P i))
            (effectiveState s).radial.keep s.radial.profile s.radial.scale:=by
  obtain ⟨H,C,D,hC,hD,h⟩:=CenteredMomentUniformRadialComparison.actual_original_radial_comparison
    epsilon ((fixedConductorFactor:ℝ)*bΦ) xi saving L hepsilon
    (mul_pos conductorFactor_pos hbΦ) hxi B J hB
  obtain ⟨n,T,Ct,hCt,hprofile⟩:=
    CenteredMomentFiniteProfileExceptional.normPowerProfile_source_control a b ha H
  let S:=T∪{(0,0)}
  have hS:(0,0)∈S:=by simp [S]
  refine ⟨n,S,C*Ct^2,D*Ct^2,by positivity,by positivity,?_⟩
  filter_upwards [h] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro Bmask s Wlong Wshort hsLong hsShort α F pool β P t along bshort E hlength hE hchildren
  by_cases hzero:sourceControl S Wlong=0
  · have hw:=sourceControl_zero S hS Wlong hzero
    subst Wlong
    simp [polynomial,summand,radialEnergy]
  let G:=normPowerProfile Wlong a b ha hsLong (Wlong.smooth ⊤) t
  let Src:=Ct*(S.sup (schwartzSeminormFamily ℝ ℝ ℂ) Wlong)*(1+‖t‖)^n
  have hSrc:0<Src:=mul_pos (mul_pos hCt <| lt_of_le_of_ne (sourceControl_nonneg S Wlong) <| Ne.symm hzero) <| by positivity
  have hnorm :=
    (hprofile Wlong hsLong t).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Seminorm.le_def.mp (Finset.sup_mono (Finset.subset_union_left:T⊆T∪{(0,0)})) Wlong) hCt.le) <| by positivity
  obtain ⟨Pbound,hPbound,hbound⟩:=CenteredMomentCommonMaskRadialEnergy.slots_bounded F pool β P
  have hh:=hZ.2 (fun _=>G) (naturalCharacter s.character)
    (fun z=>∏i∈F,naturalSlot (naturalCharacter s.character z) (pool i) (β i) (P i))
    (fun _=>t) (effectiveState s).radial.keep s.radial.profile s.radial.scale Pbound
    Wshort a b s.width along bshort E Src
    (max 1 <| (fixedConductorFactor:ℝ)*bΦ*Z^s.width)
    s.radial.scale_pos s.radial.nonneg (fun z=>hbound _)
    (effective_character_nonprincipal s) hb hsShort (Wshort.smooth ⊤)
    hlength (effective_character_cap s hbΦ.le) hE hSrc (fun _ _=>hnorm)
    (le_max_left _ _) (fun z hz=>(effective_character_cap s hbΦ.le z hz).trans <| le_max_right _ _)
    hchildren
  have hG:(G:ℝ→ℂ)=normPowerProfile Wlong a b ha hsLong (Wlong.smooth ⊤) t:=rfl
  simp only [hG,CenteredMomentNaturalMaskedFloor.twist_polynomial _ Wlong a b ha hsLong t] at hh
  apply hh.trans_eq
  ring

end OAI.SevenEighths.CenteredMomentEnergyReferenceHomogeneous

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceHomogeneousError
open scoped Classical SchwartzMap
open HeckeFamily HeckeDyadic ConcreteTraceCRT CenteredMomentCommonMaskExpansion
open CenteredMomentCommonMaskEnergy CenteredMomentOriginalReflectionErrorMass
open CenteredMomentNaturalFixedRaySource CenteredMomentOriginalRadialComparison
open CenteredMomentAbsoluteEnergy QuadraticInitialBound

theorem natural_remaining_homogeneous_bound {α : Type*} (F T : Finset α) (hT : T⊆F)
    (W : ℝ→ℂ) (bshort Bshort : ℝ) (b M : α→ℝ)
    (hBshort : 0≤Bshort) (hM : ∀j∈F,0≤M j)
    (hW : ∀x,‖W x‖≤Bshort) (hsW : Function.support W⊆Set.Iic bshort)
    (χ : Character) (pool : α→HeckeIdeals) (β : α→HeckeIdeal→ℂ)
    (P : α→ℝ) (X omega : ℝ) (hX : 0<X) (hP : ∀j∈T,0<P j)
    (hβ : ∀j∈T,∀I∈pool j,‖β j I‖≤M j)
    (hs : ∀j∈T,∀I∈pool j,β j I≠0 → 𝒩 I≤b j*P j) :
    ‖polynomial χ false W X 0 omega*∏j∈T,naturalSlot χ (pool j) (β j) (P j)‖^2≤
      errorConstant F bshort 1 b M*Bshort^2*X*∏j∈T,P j := by
  have hshort:=pow_le_pow_left₀ (norm_nonneg _)
    (plain_polynomial_bound χ W bshort Bshort X omega hBshort hX hW hsW) 2
  rw [mul_pow,Real.sq_sqrt hX.le] at hshort
  have hj (j:α) (hj:j∈T):
      ‖naturalSlot χ (pool j) (β j) <| P j‖^2≤(128*max 1 (b j)*M j)^2*P j := by
    simpa only [mul_pow,Real.sq_sqrt (hP j hj).le] using (pow_le_pow_left₀ (norm_nonneg _)
      (naturalSlot_ideal_bound χ (pool j) (β j) (b j) (M j) (P j)
        (hM j <| hT hj) (hP j hj) (hβ j hj) <| hs j hj) 2)
  have hc₀ : (128*max 1 bshort)^2*(∏j∈T,(128*max 1 (b j)*M j)^2)≤
      errorConstant F bshort 1 b M := by
    have hp : (∏j∈T,(128*max 1 (b j)*M j)^2)≤∏j∈F,max 1 ((128*max 1 (b j)*M j)^2) :=
      Finset.prod_le_prod₀ (fun j _=>sq_nonneg _) (fun j _=>le_max_right 1 _) |>.trans
        <| Finset.prod_le_prod_of_subset_of_one_le₀ hT (fun j _=>by positivity)
          fun j _ _=>le_max_left 1 _
    unfold errorConstant
    simp only [mul_one]
    exact mul_le_mul (by linarith [sq_nonneg (128*max 1 bshort)]) hp
      (Finset.prod_nonneg fun j _=>sq_nonneg _) <| by positivity
  have hc : (128*max 1 bshort*Bshort)^2*(∏j∈T,(128*max 1 (b j)*M j)^2)≤
      errorConstant F bshort 1 b M*Bshort^2 := le_of_eq_of_le (by ring)
      <| mul_le_mul_of_nonneg_right hc₀ <| sq_nonneg Bshort
  exact le_trans
    (le_of_eq_of_le
      (by
      simp only [norm_mul,mul_pow,norm_prod,Finset.prod_pow])
      <| mul_le_mul hshort (Finset.prod_le_prod₀ (fun j _=>sq_nonneg _) hj)
        (Finset.prod_nonneg fun j _=>sq_nonneg _) <| by positivity)
    <| le_of_eq_of_le
      (by
      rw [Finset.prod_mul_distrib];ring)
      <| le_of_le_of_eq
        (mul_le_mul_of_nonneg_right hc <| mul_nonneg hX.le <| Finset.prod_nonneg fun j hj=>hP j hj |>.le)
        <| by ring

theorem natural_reference_error_homogeneous {α:Type*}(F:Finset α)(bshort:ℝ)(b M:α→ℝ)
    (hM:∀i∈F,0≤M i):
    ∃C:ℝ,0<C ∧ ∀(T:Finset α),T⊆F → ∀W:𝒮ℂ,
      Function.support (W:ℝ→ℂ)⊆Set.Iic bshort →
      ∀(χ:HeckeO→Character)(pool:α→HeckeIdeals)(β:α→HeckeIdeal→ℂ)(P:α→ℝ)
        (t X K:ℝ)(Φ:𝒮ℂ)(keep:HeckeO→Prop),
      0<X → 0<K → (∀i∈T,0<P i) →
      (∀i∈T,∀I∈pool i,Prime I) →
      (∀i∈T,∀I∈pool i,‖β i I‖≤M i) →
      (∀i∈T,∀I∈pool i,β i I≠0 → 𝒩 I≤b i*P i) →
      (∀z:HeckeO,0≤(Φ <| ‖eisEmbedding z‖^2/K).re) →
      radialEnergy (fun z=>polynomial (χ z) false W X 0 t *
        ∏i∈T,naturalSlot (χ z) (pool i) (heightCoefficient (β i) t) (P i)) keep Φ K≤
        C*schwartzSeminormFamily ℝ ℝ ℂ (0,0) W^2*
          diagonalControl Φ*max 1 K*X*∏i∈T,P i:=by
  refine ⟨errorConstant F bshort 1 b M,errorConstant_pos _ _ _ _ _,?_⟩
  intro T hT W hsW χ pool β P t X K Φ keep hX hK hP hp hβ hs hΦ
  let A:=schwartzSeminormFamily ℝ ℝ ℂ (0,0) W
  have hA:0≤A:=apply_nonneg _ _
  let R:=fun z:HeckeO=>polynomial (χ z) false W X 0 t *
    ∏i∈T,naturalSlot (χ z) (pool i) (heightCoefficient (β i) t) (P i)
  let V:=errorConstant F bshort 1 b M*A^2*X*∏i∈T,P i
  have hV:0≤V:=by
    dsimp only [V]
    exact mul_nonneg (mul_nonneg (mul_nonneg (errorConstant_pos F bshort 1 b M).le
      <| sq_nonneg A) hX.le) <| Finset.prod_nonneg fun i hi=>hP i hi |>.le
  have hr(z:HeckeO):‖R z‖^2≤V:=by
    exact natural_remaining_homogeneous_bound F T hT W bshort A b M hA hM (SchwartzMap.norm_le_seminorm ℝ W) hsW
      (χ z) pool (fun i=>heightCoefficient (β i) t) P X t hX hP
      (fun i hi I hI=>by rw [heightCoefficient_norm _ _ _ (hp i hi I hI).ne_zero];exact hβ i hi I hI)
      fun i hi I hI hn=>hs i hi I hI <| left_ne_zero_of_mul hn
  have hsum :=
    Summable.of_nonneg_of_le (fun z=>mul_nonneg (norm_nonneg _) <| sq_nonneg _)
      (fun z=>mul_le_mul_of_nonneg_left (hr z) <| norm_nonneg _)
      <| radial_norm_summable Φ K hK |>.mul_right V
  apply radialEnergy_le_absolute_mass R keep Φ K hΦ hsum |>.trans
  exact le_trans
    (le_of_le_of_eq
      (hsum.tsum_le_tsum
      (fun z=>mul_le_mul_of_nonneg_left (hr z) <| norm_nonneg _)
      <| radial_norm_summable Φ K hK |>.mul_right V)
      tsum_mul_right)
    <| le_of_le_of_eq (mul_le_mul_of_nonneg_right
      (radial_weight_lattice_bound_all Φ K hK) hV) <| by ring

end OAI.SevenEighths.CenteredMomentEnergyReferenceHomogeneousError
