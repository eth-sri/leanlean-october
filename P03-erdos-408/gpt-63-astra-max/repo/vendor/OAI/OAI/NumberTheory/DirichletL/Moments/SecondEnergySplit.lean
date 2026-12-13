module

public import OAI.NumberTheory.DirichletL.Moments.SecondLiveBlock

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondActivePhysicalDictionary
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondSectorColumns CenteredMomentSecondSectorFrequency
open CenteredMomentActiveSource CenteredMomentFirstSectors CenteredMomentSupport
open CenteredMomentHeckeColumnWindow CenteredMomentCanonicalFirst CenteredMomentSecondCanonical
open CenteredMomentSecondCanonicalNonunit CenteredMomentSectorLocalization
open CenteredMomentSecondWholeKernel CenteredMomentSecondSectorRetained

section
variable (C:HeckeIdeal) (hC:C≠0) (S:HeckeIdeals)

theorem sectorPool_active (β:HeckeIdeal→ℂ):
    sectorPool C hC (activeSource S β)=(sectorPool C hC S).filter (fun I=>β (C*I)≠0):=by
  ext I
  simp only [sectorPool,Finset.mem_filter,mem_residualPool,supportedColumns_active]
  tauto

theorem sector_sum_active (β f:HeckeIdeal→ℂ)
    (hf:∀I,β (C*I)=0→f I=0):
    (∑I∈sectorPool C hC <| activeSource S β,f I)=∑I∈sectorPool C hC S,f I:=by
  rw [sectorPool_active,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases h:β (C*I)=0
  · grind
  · simp [*]

end

theorem sector_pair_sum_active (C D:HeckeIdeal)(hC:C≠0)(hD:D≠0)
    (S:HeckeIdeals)(β:HeckeIdeal→ℂ)(f:HeckeIdeal→HeckeIdeal→ℂ)
    (hleft:∀I J,β (C*I)=0→f I J=0)(hright:∀I J,β (D*J)=0→f I J=0):
    (∑I∈sectorPool C hC <| activeSource S β,∑J∈sectorPool D hD <| activeSource S β,f I J)=
      ∑I∈sectorPool C hC S,∑J∈sectorPool D hD S,f I J:=by
  simp_rw [sector_sum_active D hD S β _ <| hright _]
  apply sector_sum_active C hC S β
  intro I h
  exact Finset.sum_eq_zero fun J hJ=>hleft I J h

variable (η:Character) (t:ℝ) (S:HeckeIdeals) (β:HeckeIdeal→ℂ) (C D:HeckeIdeal) (hC:Supported C)
  (hD:Supported D)

theorem sectorFrequency_active (F:HeckeO→HeckeIdeal→HeckeIdeal→ℂ)(z:HeckeO):
    sectorFrequency η t S β C D hC hD F z=
      sectorFrequency η t (activeSource S β) β C D hC hD F z:=by
  let f :=fun I J=>
    if hI:Supported (C*I) then if hJ:Supported (D*J) then
      (if IsCoprime I J then idealCorrelation (C*I) (D*J) hI hJ z else 0)*
        (β (C*I)*heightCoeff η t I*star (β (D*J)*heightCoeff η t J))*F z I J
      else 0 else 0
  have he (T:HeckeIdeals):
      sectorFrequency η t T β C D hC hD F z=
        ∑I∈sectorPool C hC.1 T,∑J∈sectorPool D hD.1 T,f I J:=by
    calc
      _=∑I:sectorPool C hC.1 T,∑J:sectorPool D hD.1 T,f I J:=by
        unfold sectorFrequency
        apply Finset.sum_congr rfl
        intro I hI
        apply Finset.sum_congr rfl
        intro J hJ
        grind
      _=_:=by
        simp_rw [Finset.sum_coe_sort]
        exact Finset.sum_coe_sort (sectorPool C hC.1 T)
          (∑J∈sectorPool D hD.1 T,f · J)
  rw [he S,he <| activeSource S β]
  symm
  apply sector_pair_sum_active C D hC.1 hD.1 S β f
  · intro I J h
    simp only [f,h,zero_mul,mul_zero]
    split_ifs <;> rfl
  · intro I J h
    simp only [f,h,zero_mul,star_zero,mul_zero]
    split_ifs <;> rfl

theorem physicalBlock_active (U:Finset <| CommonIndex C D)
    (R:ℝ)(rows:Finset HeckeO)(W:𝒮ℂ)(K:ℝ)(n:Fin 4→ℤ):
    physicalBlock η t S β C D hC hD U R rows W K n=
      physicalBlock η t (activeSource S β) β C D hC hD U R rows W K n:=by
  unfold physicalBlock
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  exact sectorFrequency_active η t S β C D hC hD
    (fun j I J=>physicalKernel C D W K R j I J*
      ((dyadicWeight (n 0) (secondEffectiveScale C D
        (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) K)*
        dyadicWeight (n 1) (normValue z)*dyadicWeight (n 2) 𝒩 I*
        dyadicWeight (n 3) 𝒩 J:ℝ):ℂ)) _

end OAI.SevenEighths.CenteredMomentSecondActivePhysicalDictionary

namespace OAI.SevenEighths.CenteredMomentSecondDyadicRowSupport
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondLiveBlock CenteredMomentSectorLocalization CenteredMomentCanonicalFirst

section
variable (rows:Finset HeckeO) (n:Fin 4→ℤ)

def dyadicRows :Finset HeckeO:=
  rows.filter fun z=>dyadicWeight (n 1) (normValue z)≠0

theorem mem_dyadicRows (z:HeckeO):
    z∈dyadicRows rows n ↔ z∈rows ∧ dyadicWeight (n 1) (normValue z)≠0:=
  Finset.mem_filter

theorem dyadicRows_subset :dyadicRows rows n⊆rows:=
  Finset.filter_subset _ _

section
variable (z:HeckeO) (hz:z∈dyadicRows rows n)
include hz

theorem dyadicRows_norm :
    dyadicScale (n 1)/4<normValue z ∧ normValue z<dyadicScale (n 1):=
  dyadicWeight_support (n 1) (mem_dyadicRows rows n z |>.mp hz).2

theorem dyadicRows_nonzero :z≠0:=by
  have hn :=div_pos (dyadicScale_pos <| n 1) (by norm_num) |>.trans
    (dyadicRows_norm rows n z hz).1
  intro he
  simp only [he,normValue_eq_embedding,map_zero,norm_zero,zero_pow (by decide : 2≠0)] at hn
  exact lt_irrefl 0 hn

end

theorem dyadicRows_power_cap (Z:ℝ)(hZ:1<Z)
    (z:HeckeO)(hz:z∈dyadicRows rows n):
    𝒩 ⟮z⟯≤Z^(Real.logb Z <| dyadicScale <| n 1):=by
  rw [Real.rpow_logb (zero_lt_one.trans hZ) (ne_of_gt hZ) <| dyadicScale_pos <| n 1]
  exact (dyadicRows_norm rows n z hz).2.le

end

variable (η:Character) (t:ℝ) (S:HeckeIdeals) (β:HeckeIdeal→ℂ) (C D:HeckeIdeal) (hC:Supported C)
  (hD:Supported D) (U:Finset <| CommonIndex C D) (R:ℝ) (rows:Finset HeckeO) (W:𝒮ℂ) (K:ℝ)
  (n:Fin 4→ℤ)

theorem physicalBlock_dyadic_rows :
    physicalBlock η t S β C D hC hD U R rows W K n=
      physicalBlock η t S β C D hC hD U R (dyadicRows rows n) W K n:=by
  unfold physicalBlock dyadicRows
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hd:dyadicWeight (n 1) (normValue z)=0
  · simp only [hd,ne_eq,not_true_eq_false,mul_zero,zero_mul,
      Complex.ofReal_zero,Finset.sum_const_zero,ite_self]
  · simp [*]

theorem physicalBlock_live_dyadic_rows :
    physicalBlock η t S β C D hC hD U R rows W K n=
      physicalBlock η t S β C D hC hD U R (dyadicRows (liveRows C D U R rows) n) W K n:=
  physicalBlock_live_rows η t S β C D hC hD U R rows W K n |>.trans
    <| physicalBlock_dyadic_rows η t S β C D hC hD U R _ W K n

end OAI.SevenEighths.CenteredMomentSecondDyadicRowSupport

namespace OAI.SevenEighths.CenteredMomentSecondEnergySplit
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondLiveBlock
open CenteredMomentSecondBlockAggregate CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondRetainedAggregate CenteredMomentSecondCanonical
open CenteredMomentSecondCanonicalNonunit CenteredMomentCanonicalFirst
open CenteredMomentSecondRetainedRows CenteredMomentSectorLocalization
open CenteredMomentHeckeColumnWindow CenteredMomentSecondLocalization CenteredMomentActiveSource
open CenteredMomentRestrictedEnergy CenteredMomentChildRows RayFourExpansion

lemma physicalBlock_filter_split (η:Character)(t:ℝ)(S:HeckeIdeals)(β:HeckeIdeal→ℂ)
    (C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(U:Finset <| CommonIndex C D)
    (R:ℝ)(rows:Finset HeckeO)(W:𝒮ℂ)(K:ℝ)(n:Fin 4→ℤ)(p:HeckeO→Prop):
    physicalBlock η t S β C D hC hD U R rows W K n=
      physicalBlock η t S β C D hC hD U R (rows.filter p) W K n+
      physicalBlock η t S β C D hC hD U R (rows.filter (¬p ·)) W K n:=by
  exact Finset.sum_filter_add_sum_filter_not rows p _ |>.symm

section
variable (C D:HeckeIdeal) (U:Finset <| CommonIndex C D) (R:ℝ)

def sourceRows :Finset HeckeO:=
  liveRows C D U R <| retainedRows R <| commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U

lemma sourceRows_nonzero (z:HeckeO)(hz:z∈sourceRows C D U R):z≠0:=
  liveRows_geometry C D U R _ z hz |>.2.1

end

section
variable (exceptional:Bool) (η:Character) (χ:RayCharacter) (Q:HeckeIdeal) (m:HeckeO) (C D:HeckeIdeal)
  (U:Finset <| CommonIndex C D) (R:ℝ)

def partRows :Finset HeckeO:=
  sourceRows C D U R |>.filter fun z=>if exceptional then
    CenteredExceptionalProfile.FixedInducingRow (childCharacter η χ) Q m
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z
    else nonexceptional η χ Q m (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z

lemma partRows_false :
    partRows false η χ Q m C D U R=(sourceRows C D U R).filter (¬CenteredExceptionalProfile.FixedInducingRow (childCharacter η χ) Q m
        (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) ·):=by
  ext z
  simp only [partRows,Bool.false_eq_true,ite_false,Finset.mem_filter,nonexceptional]
  exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,sourceRows_nonzero C D U R z h.1,h.2⟩⟩

end

section
variable (exceptional:Bool) (η:Character) (χ:RayCharacter) (Q:HeckeIdeal) (m:HeckeO) (t:ℝ)
  (S:HeckeIdeals) (β:HeckeIdeal→ℂ) (W:𝒮ℂ) (K Tsec Z ξ H:ℝ)

def partEnergy :ℂ:=
  ∑p∈liveLabels η S β,heightCoeff η t p.val.1*star (heightCoeff η t p.val.2)*
    ∑U:Finset (CommonIndex p.val.1 p.val.2),
      ∑n:SourceBlocks p.val.1 p.val.2 U K (frequencyRadius Tsec Z ξ) H,
        physicalBlock η t (activeSource S β) β p.val.1 p.val.2
          (commonLabels_supported (activeSource S β) _ _ p.property).1
          (commonLabels_supported (activeSource S β) _ _ p.property).2 U
          (frequencyRadius Tsec Z ξ)
          (partRows exceptional η χ Q m p.val.1 p.val.2 U <| frequencyRadius Tsec Z ξ)
          W K (fun i=>(n i:ℤ))

theorem original_energy_split (hK:0<K)
    (hH:∀I∈S,β I≠0→𝒩 I≤H):
    secondRetainedEnergy η t S β W K Tsec Z ξ=
      partEnergy true η χ Q m t S β W K Tsec Z ξ H+
      partEnergy false η χ Q m t S β W K Tsec Z ξ H:=by
  rw [original_live_blocks η t S β W K Tsec Z ξ H hK hH]
  unfold partEnergy
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [←mul_add,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro U hU
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [partRows_false]
  apply physicalBlock_filter_split

end

theorem partEnergy_norm_le (exceptional:Bool)(η:Character)(χ:RayCharacter)(Q:HeckeIdeal)(m:HeckeO)(t:ℝ)
    (S:HeckeIdeals)(β:HeckeIdeal→ℂ)(W:𝒮ℂ)(K Tsec Z ξ H:ℝ):
    ‖partEnergy exceptional η χ Q m t S β W K Tsec Z ξ H‖≤
  ∑p∈liveLabels η S β,
    ∑U:Finset (CommonIndex p.val.1 p.val.2),
      ∑n:SourceBlocks p.val.1 p.val.2 U K (frequencyRadius Tsec Z ξ) H,
        ‖physicalBlock η t (activeSource S β) β p.val.1 p.val.2
          (commonLabels_supported (activeSource S β) _ _ p.property).1
          (commonLabels_supported (activeSource S β) _ _ p.property).2 U
          (frequencyRadius Tsec Z ξ)
          (partRows exceptional η χ Q m p.val.1 p.val.2 U <| frequencyRadius Tsec Z ξ)
          W K fun i=>(n i:ℤ)‖
 :=by
  unfold partEnergy
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro p hp
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
    (common_height_norm_le_one η t _ _
      (commonLabels_supported (activeSource S β) _ _ p.property).1.1
      (commonLabels_supported (activeSource S β) _ _ p.property).2.1) |>.trans
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro U hU
  exact norm_sum_le _ _

end OAI.SevenEighths.CenteredMomentSecondEnergySplit
