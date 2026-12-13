module

public import OAI.NumberTheory.DirichletL.Moments.SecondDivisorSupport
public import OAI.NumberTheory.DirichletL.Moments.SecondEnergySplit
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalKernel

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalFamily
open scoped Classical SchwartzMap Topology
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondCanonicalLedger
open CenteredMomentPartitionNorm CenteredMomentSecondHeightFamily CenteredMomentSecondRadicalBudget
open CenteredMomentSecondRetainedWidth CenteredMomentSecondSixthReduction
open CenteredMomentSecondSixthSource CenteredMomentSecondRadicalColumns
open CenteredMomentSecondReducedPredicate CenteredMomentSecondLiveBlock
open CenteredMomentSecondBlockSupport CenteredMomentSecondPhysicalBlock
open CenteredMomentHeckeColumnWindow CenteredMomentChildRows CenteredMomentRestrictedEnergy
open CenteredMomentSectorLocalization RayFourExpansion CenteredExceptionalProfile
open CenteredMomentReflectedSource

theorem span_thirty_six_norm : ⟮(36:HeckeO)⟯.absNorm=1296 := by
  have h := ActualEisensteinCubic.rational_modulus_card 36 <| by norm_num
  exact h

theorem reflected_modulus_bound (τ:Character) :
    (reflected τ).modulus.absNorm≤1296*τ.modulus.absNorm := by
  have h := HeckePrimeScale.product_modulus_bound τ <| HeckeUnitRows.character (-1:HeckeOˣ)
  change (reflected τ).modulus.absNorm≤τ.modulus.absNorm*⟮(36:HeckeO)⟯.absNorm at h
  simpa only [span_thirty_six_norm,mul_comm] using h

section
variable (C D:HeckeIdeal) (hC:Supported C)
include hC

section
variable (hD:Supported D) (hCD:primeSupport C=primeSupport D) (S:Finset <| CommonIndex C D)
include hCD

theorem common_subproduct_dvd_left :
    (∏P∈S,P.val)∣C := by
  have h₁ := Finset.prod_dvd_prod_of_subset S Finset.univ
    (fun P =>P.val) <| Finset.subset_univ S
  have h₂ : (∏P:CommonIndex C D,P.val)∣
      ∏P:CommonIndex C D,⟮commonPrime C D P⟯^leftExponent C D P := by
    apply Finset.prod_dvd_prod_of_dvd
    intro P _
    rw [commonPrime_span C D hC]
    exact dvd_pow_self _ <| Nat.ne_zero_of_lt <| leftExponent_pos C D P
  rw [left_ideal_product C D hC hCD] at h₂
  exact h₁.trans h₂

include hD in
theorem common_subproduct_dvd_right :
    (∏P∈S,P.val)∣D := by
  have h₁ := Finset.prod_dvd_prod_of_subset S Finset.univ
    (fun P =>P.val) <| Finset.subset_univ S
  have h₂ : (∏P:CommonIndex C D,P.val)∣
      ∏P:CommonIndex C D,⟮commonPrime C D P⟯^rightExponent C D P := by
    apply Finset.prod_dvd_prod_of_dvd
    intro P _
    rw [commonPrime_span C D hC]
    exact dvd_pow_self _ <| Nat.ne_zero_of_lt <| rightExponent_pos C D P
  rw [right_ideal_product C D hC hD hCD] at h₂
  exact h₁.trans h₂

end

theorem selected_nonunit_product (U:Finset <| CommonIndex C D) :
    (∏P∈U,P.val)*⟮nonunitFrequencyGenerator C D U⟯=
      ∏P∈U∪nonunitPartitionSet C D U,P.val := by
  rw [Finset.prod_union <| by
    apply Finset.disjoint_left.mpr
    intro P hP hV
    exact Finset.mem_sdiff.mp hV |>.2 hP,nonunitFrequencyGenerator_span]
  simp only [unitIdeal,commonPrime_span C D hC]

variable (hD:Supported D) (hCD:primeSupport C=primeSupport D) (U:Finset <| CommonIndex C D)
include hD hCD

theorem selected_nonunit_dvd :
    (∏P∈U,P.val)*⟮nonunitFrequencyGenerator C D U⟯∣C ∧
    (∏P∈U,P.val)*⟮nonunitFrequencyGenerator C D U⟯∣D := by
  rw [selected_nonunit_product C D hC]
  exact ⟨common_subproduct_dvd_left C D hC hCD _,
    common_subproduct_dvd_right C D hC hD hCD _⟩

theorem selected_nonunit_norm :
    (∏P∈U,P.val).absNorm*⟮nonunitFrequencyGenerator C D U⟯.absNorm≤C.absNorm ∧
    (∏P∈U,P.val).absNorm*⟮nonunitFrequencyGenerator C D U⟯.absNorm≤D.absNorm := by
  obtain ⟨h₁,h₂⟩ := selected_nonunit_dvd C D hC hD hCD U
  constructor
  · simpa only [map_mul] using Nat.le_of_dvd
      (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC.1) <| map_dvd Ideal.absNorm h₁
  · simpa only [map_mul] using Nat.le_of_dvd
      (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD.1) <| map_dvd Ideal.absNorm h₂

end

structure Family (η:Character) (C D:HeckeIdeal) (hC:Supported C) (hD:Supported D)
    (U:Finset <| CommonIndex C D) (τ:RayCharacter→Character) : Prop where
  element_eq : ∀χ n,elementCoeff (τ χ) n=
    rowTwist (HeckeRowClosure.elementHom <| childCharacter η χ)
      fixedBadMask 1 (reducedNumerator C D U) n
  height_eq : ∀χ I,Supported I→IsCoprime C I ∨ IsCoprime D I→∀t,
    heightCoeff (τ χ) t I=heightCoeff η t I*
      idealRowHom (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) I*
      rayCharacter χ (primaryGenerator I)
  physical_budget : ∀(t:ℝ)(S:HeckeIdeals)(β:HeckeIdeal→ℂ)(R:ℝ)(rows:Finset HeckeO)
      (W:𝒮ℂ)(K:ℝ),0<K→∀n:Fin 4→ℤ,
    physicalBlock η t S β C D hC hD U R rows W K n≠0→∀χ,
    (τ χ).modulus.absNorm≤η.modulus.absNorm*fixedFactor*(∏P∈U,P.val).absNorm*
      ⟮nonunitFrequencyGenerator C D U⟯.absNorm ∧
    ∀Z:ℝ,1<Z→∀z∈liveRows C D U R rows,
      Real.logb Z (normValue z)+Real.logb Z (τ χ |>.modulus.absNorm:ℝ)≤
        Real.logb Z R+Real.logb Z (η.modulus.absNorm:ℝ)-
        Real.logb Z (normValue <| commonFrequencyGenerator C D)+
        Real.logb Z 𝒩 (∏P∈U,P.val)+Real.logb Z (4*(fixedFactor:ℝ))

theorem exists_exceptional_family (η:Character) (C D:HeckeIdeal)
    (hC:Supported C) (hD:Supported D) (hCD:primeSupport C=primeSupport D)
    (U:Finset <| CommonIndex C D) : ∃τ,Family η C D hC hD U τ := by
  choose τ he ht hrest using fun χ:RayCharacter=>exists_retained_width_family η χ C D hC U
  refine ⟨τ,he,?_,?_⟩
  · intro χ I hI hi t
    rw [ht χ I hI t]
    rcases hi with hi|hi
    · rw [residual_sixth_coefficient C D hC hCD U I hI hi]
    · rw [residual_sixth_coefficient_right C D hC hD hCD U I hI hi]
  · intro t S β R rows W K hK n hne χ
    obtain ⟨w,_,hwc⟩:=physicalBlock_nonzero_common η t S β C D hC hD hCD U R
      (liveRows C D U R rows) (fun z hz=>liveRows_geometry C D U R rows z hz |>.2.1)
      W K hK n <| by
        rwa [←physicalBlock_live_rows η t S β C D hC hD U R rows W K n]
    obtain ⟨hN,hwidth⟩:=hrest χ hD hCD (nonunitFrequencyGenerator C D U*w) hwc
    refine ⟨hN,?_⟩
    intro Z hZ z hz
    exact hwidth Z R hZ z (liveRows_weight C D U R rows z hz) |>.2.2.2.2.2

namespace Family
variable {η:Character} {C D:HeckeIdeal} {hC:Supported C} {hD:Supported D}
  {U:Finset <| CommonIndex C D} {τ:RayCharacter→Character}

variable (h:Family η C D hC hD U τ)
include h

section
variable (χ:RayCharacter) (Q:HeckeIdeal) (m z:HeckeO) (hm:m≠0) (hz:z≠0)
  (hml:ConcretePrimeRowBridge.goodLambda∣m) (hm2:(2:HeckeO)∣m)
include hm hml hm2

theorem nonexceptional_iff :
    nonexceptional η χ Q m (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z ↔
      z≠0 ∧ ¬FixedInducingRow (τ χ) Q fixedBadMask 1 z :=
  actual_nonexceptional_iff η (τ χ) χ C D hC U (h.element_eq χ) Q m z hm hml hm2

include hz in
theorem inducing_iff :
    FixedInducingRow (childCharacter η χ) Q m
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z ↔
      FixedInducingRow (τ χ) Q fixedBadMask 1 z :=
  actual_reduced_inducing_iff η (τ χ) χ C D hC U (h.element_eq χ) Q m z hm hz hml hm2

end

theorem physical_conductor_bounds (hCD:primeSupport C=primeSupport D)
    (t:ℝ)(S:HeckeIdeals)(β:HeckeIdeal→ℂ)(R:ℝ)(rows:Finset HeckeO)
    (W:𝒮ℂ)(K:ℝ)(hK:0<K)(n:Fin 4→ℤ)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0)(χ:RayCharacter) :
    (τ χ).modulus.absNorm≤η.modulus.absNorm*fixedFactor*C.absNorm ∧
    (τ χ).modulus.absNorm≤η.modulus.absNorm*fixedFactor*D.absNorm := by
  have hN := h.physical_budget t S β R rows W K hK n hne χ |>.1
  obtain ⟨h₁,h₂⟩ := selected_nonunit_norm C D hC hD hCD U
  constructor
  · exact hN.trans <| by
      simpa only [mul_assoc] using (Nat.mul_le_mul_left (η.modulus.absNorm*fixedFactor) h₁)
  · exact hN.trans <| by
      simpa only [mul_assoc] using (Nat.mul_le_mul_left (η.modulus.absNorm*fixedFactor) h₂)

end Family

def expandedConductor (τ:Character)(R C:HeckeIdeal)(z:HeckeO):ℕ :=
  τ.modulus.absNorm*⟮fixedBadMask⟯.absNorm*⟮(72:HeckeO)⟯.absNorm*
    (R.absNorm*C.absNorm)*⟮z⟯.absNorm

def expandedFactor (η:Character):ℕ :=
  1296*η.modulus.absNorm*fixedFactor*⟮fixedBadMask⟯.absNorm*
    ⟮(72:HeckeO)⟯.absNorm

theorem expanded_conductor_bounds {η:Character}{C D:HeckeIdeal}{hC:Supported C}{hD:Supported D}
    {U:Finset <| CommonIndex C D}{τ:RayCharacter→Character}
    (h:Family η C D hC hD U τ)(hCD:primeSupport C=primeSupport D)
    (t:ℝ)(S:HeckeIdeals)(β:HeckeIdeal→ℂ)(radius:ℝ)(rows:Finset HeckeO)
    (W:𝒮ℂ)(K:ℝ)(hK:0<K)(n:Fin 4→ℤ)
    (hne:physicalBlock η t S β C D hC hD U radius rows W K n≠0)
    (χ ξ:RayCharacter)(R:HeckeIdeal)(z:HeckeO) :
    expandedConductor (τ χ) R C z≤
      expandedFactor η*R.absNorm*C.absNorm*D.absNorm*⟮z⟯.absNorm ∧
    expandedConductor (reflected <| τ ξ) R D z≤
      expandedFactor η*R.absNorm*C.absNorm*D.absNorm*⟮z⟯.absNorm := by
  have hl := h.physical_conductor_bounds hCD t S β radius rows W K hK n hne χ |>.2
  have hr := h.physical_conductor_bounds hCD t S β radius rows W K hK n hne ξ |>.1
  have hl' : (τ χ).modulus.absNorm≤1296*(η.modulus.absNorm*fixedFactor*D.absNorm) := hl.trans <| Nat.le_mul_of_pos_left _ <| by norm_num
  have hr' := reflected_modulus_bound (τ ξ) |>.trans <| Nat.mul_le_mul_left 1296 hr
  constructor
  · calc
      _≤
        1296*(η.modulus.absNorm*fixedFactor*D.absNorm)*
          ⟮fixedBadMask⟯.absNorm*⟮(72:HeckeO)⟯.absNorm*
          (R.absNorm*C.absNorm)*⟮z⟯.absNorm := by
            unfold expandedConductor
            gcongr
      _=_ := by unfold expandedFactor;ring
  · calc
      _≤
        1296*(η.modulus.absNorm*fixedFactor*C.absNorm)*
          ⟮fixedBadMask⟯.absNorm*⟮(72:HeckeO)⟯.absNorm*
          (R.absNorm*D.absNorm)*⟮z⟯.absNorm := by
            unfold expandedConductor
            gcongr
      _=_ := by unfold expandedFactor;ring

theorem live_norm_le_four_radius (C D:HeckeIdeal)(U:Finset <| CommonIndex C D)
    (radius:ℝ)(rows:Finset HeckeO)(z:HeckeO)(hz:z∈liveRows C D U radius rows) :
    normValue z≤4*radius := by
  obtain ⟨hr,hg,hv,_,_,hn,_⟩ := retained_geometry radius
    (commonFrequencyGenerator C D) (nonunitFrequencyGenerator C D U) z
    <| liveRows_weight C D U radius rows z hz
  have hG := normValue_ge_one _ hg
  have hV := normValue_ge_one _ hv
  exact hn.trans <| div_le_self (by positivity) <| by
    nlinarith [mul_nonneg (sub_nonneg.mpr hG) (sub_nonneg.mpr hV)]

end OAI.SevenEighths.CenteredMomentSecondExceptionalFamily

namespace OAI.SevenEighths.CenteredMomentSecondChildRadialWidth
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve RayFourExpansion CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonical CenteredMomentSecondPhysicalBlock CenteredMomentSecondLiveBlock
open CenteredMomentSecondDyadicRowSupport CenteredMomentSectorLocalization
open CenteredMomentSecondExceptionalFamily CenteredMomentSecondRadicalBudget

theorem physicalBlock_live_dyadic_witness (η:Character)(t:ℝ)
    (S:HeckeIdeals)(β:HeckeIdeal→ℂ)(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)
    (U:Finset <| CommonIndex C D)(R:ℝ)(rows:Finset HeckeO)(W:𝒮ℂ)(K:ℝ)(n:Fin 4→ℤ)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    ∃z:HeckeO,z∈liveRows C D U R rows ∧ z∈dyadicRows rows n ∧
      z≠0 ∧ dyadicScale (n 1)<4*normValue z := by
  rw [physicalBlock_live_dyadic_rows η t S β C D hC hD U R rows W K n] at hne
  unfold physicalBlock at hne
  obtain ⟨z,hz,_⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hl,hd⟩:=mem_dyadicRows _ n z |>.mp hz
  have hz':z∈dyadicRows rows n:=mem_dyadicRows rows n z |>.mpr
    ⟨Finset.mem_filter.mp hl |>.1,hd⟩
  exact ⟨z,hl,hz',dyadicRows_nonzero rows n z hz',by
    have hh:=dyadicRows_norm rows n z hz' |>.1
    linarith⟩

section Family
variable {η:Character}{C D:HeckeIdeal}{hC:Supported C}{hD:Supported D}
  {U:Finset <| CommonIndex C D}{τ:RayCharacter→Character}
  (h:Family η C D hC hD U τ)
  (t:ℝ)(S:HeckeIdeals)(β:HeckeIdeal→ℂ)(R:ℝ)(rows:Finset HeckeO)
  (W:𝒮ℂ)(K:ℝ)(hK:0<K)(n:Fin 4→ℤ)
  (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0)
include h hK hne

theorem dyadic_log_budget (Z:ℝ)(hZ:1<Z)(χ:RayCharacter) :
    Real.logb Z (dyadicScale <| n 1)+Real.logb Z (τ χ |>.modulus.absNorm:ℝ)≤
      Real.logb Z R+Real.logb Z (η.modulus.absNorm:ℝ)-
        Real.logb Z (normValue <| commonFrequencyGenerator C D)+
        Real.logb Z 𝒩 (∏P∈U,P.val)+Real.logb Z (16*(fixedFactor:ℝ)) := by
  obtain ⟨z,hzl,_,hz0,hscale⟩:=physicalBlock_live_dyadic_witness η t S β C D hC hD U R rows W K n hne
  have hw:=h.physical_budget t S β R rows W K hK n hne χ |>.2 Z hZ z hzl
  have hh:=Real.logb_le_logb_of_le hZ (dyadicScale_pos <| n 1) hscale.le
  rw [Real.logb_mul (by norm_num : (4:ℝ)≠0) (normValue_pos z hz0).ne'] at hh
  have hF:(0:ℝ)<fixedFactor:=by exact_mod_cast fixedFactor_pos
  have hf:Real.logb Z (16*(fixedFactor:ℝ))=
      Real.logb Z (4:ℝ)+Real.logb Z (4*(fixedFactor:ℝ)) := by
    rw [←Real.logb_mul (by norm_num : (4:ℝ)≠0) (by positivity : 4*(fixedFactor:ℝ)≠0)]
    congr 1
    ring
  rw [hf]
  linarith

omit h hK hne in

theorem radial_support_bound (Φ:ℝ→ℂ)(b:ℝ)
    (hs:Function.support Φ⊆Set.Iic b)(y:HeckeO)
    (hy:Φ (normValue y/dyadicScale (n 1))≠0) :
    normValue y≤b*dyadicScale (n 1) :=
  div_le_iff₀ (dyadicScale_pos <| n 1) |>.mp <| hs hy

theorem radial_radius_log_budget (Z:ℝ)(hZ:1<Z)(χ:RayCharacter)(b:ℝ)(hb:0<b) :
    Real.logb Z (b*dyadicScale (n 1))+Real.logb Z (τ χ |>.modulus.absNorm:ℝ)≤
      Real.logb Z R+Real.logb Z (η.modulus.absNorm:ℝ)-
        Real.logb Z (normValue <| commonFrequencyGenerator C D)+
        Real.logb Z 𝒩 (∏P∈U,P.val)+Real.logb Z (16*b*(fixedFactor:ℝ)) := by
  have hh:=dyadic_log_budget h t S β R rows W K hK n hne Z hZ χ
  have hF:(0:ℝ)<fixedFactor:=by exact_mod_cast fixedFactor_pos
  have hf:Real.logb Z (16*b*(fixedFactor:ℝ))=
      Real.logb Z b+Real.logb Z (16*(fixedFactor:ℝ)) := by
    rw [←Real.logb_mul hb.ne' (by positivity : 16*(fixedFactor:ℝ)≠0)]
    congr 1
    ring
  rw [Real.logb_mul hb.ne' (dyadicScale_pos <| n 1).ne',hf]
  linarith

end Family

end OAI.SevenEighths.CenteredMomentSecondChildRadialWidth

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalSourceFamily
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondEnergySplit
open CenteredMomentSecondLiveBlock CenteredMomentSecondExceptionalFamily
open CenteredMomentSecondExceptionalKernel CenteredMomentSecondCanonical
open CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit
open CenteredMomentSecondHeightFamily CenteredMomentChildRows RayFourExpansion
open CenteredExceptionalProfile

variable (η:Character) (χ₀:RayCharacter) (Q:HeckeIdeal)

section
variable (m:HeckeO) (C D:HeckeIdeal) (U:Finset <| CommonIndex C D) (R:ℝ) (z:HeckeO)
  (hz:z∈partRows true η χ₀ Q m C D U R)
include hz

lemma exceptional_part_nonzero :z≠0:=
  sourceRows_nonzero C D U R z (Finset.mem_filter.mp hz).1

lemma exceptional_part_inducing :
    FixedInducingRow (childCharacter η χ₀) Q m
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z:=
  Finset.mem_filter.mp hz |>.2

end

lemma actual_family_both_rows (hQ:Q≤⟮(72:HeckeO)⟯)(m:HeckeO)(hm:m≠0)
    (hml:ConcretePrimeRowBridge.goodLambda∣m)(hm2:(2:HeckeO)∣m)
    (C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(U:Finset <| CommonIndex C D)
    (τ:RayCharacter→Character)(hf:Family η C D hC hD U τ)(R:ℝ):
    (∀χ:RayCharacter,∀z∈partRows true η χ₀ Q m C D U R,
      FixedInducingRow (τ χ) Q fixedBadMask 1 z) ∧
    (∀χ:RayCharacter,∀z∈partRows true η χ₀ Q m C D U R,
      FixedInducingRow (τ χ) Q fixedBadMask 1 (-z)):=by
  have hz0:=exceptional_part_nonzero η χ₀ Q m C D U R
  have hex:=exceptional_part_inducing η χ₀ Q m C D U R
  constructor
  · intro χ z hz
    exact hf.inducing_iff χ Q m z hm (hz0 z hz) hml hm2 |>.mp <| exceptional_rows_pair η χ₀ χ χ Q hQ m _ hml hm2 _ hex |>.1 z hz
  · intro χ z hz
    have hh:=exceptional_rows_pair η χ₀ χ (χ⁻¹) Q hQ m _ hml hm2 _ hex |>.2 z hz
    simp only [inv_inv] at hh
    exact hf.inducing_iff χ Q m (-z) hm (neg_ne_zero.mpr <| hz0 z hz) hml hm2 |>.mp hh

lemma exceptional_part_live (m:HeckeO)
    (C D:HeckeIdeal)(U:Finset <| CommonIndex C D)(R:ℝ):
    liveRows C D U R (partRows true η χ₀ Q m C D U R)=
      partRows true η χ₀ Q m C D U R:=by
  apply Finset.filter_eq_self.mpr
  intro z hz
  exact liveRows_weight C D U R _ z (Finset.mem_filter.mp hz).1

end OAI.SevenEighths.CenteredMomentSecondExceptionalSourceFamily
