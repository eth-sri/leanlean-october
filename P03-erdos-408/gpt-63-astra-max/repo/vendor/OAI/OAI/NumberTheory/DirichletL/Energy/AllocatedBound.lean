module

public import OAI.NumberTheory.DirichletL.Energy.ChildState
public import OAI.NumberTheory.DirichletL.Moments.RayMaskedFloorState

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyAllocatedChildren
open scoped Classical
open HeckeFamily HeckeDyadic CenteredMomentNaturalRowSource CenteredMomentNaturalFixedRaySource
open CenteredMomentCommonMaskExpansion CenteredMomentCommonMaskEnergy
open CenteredMomentAllocatedNaturalSource CenteredMomentAllocatedNaturalRadial
open CenteredMomentDetectorDictionary CenteredMomentSecondHeightFamily
open CenteredMomentOriginalRadialComparison CenteredMomentCommonRadialData
open CenteredMomentCommonHeightEnvelope
open CenteredMomentRadialEligibleEnergy (Radial)
variable {α:Type*}[Fintype α][DecidableEq α]

lemma natural_product_eq_positive {η:Character}{z:HeckeO}(F:NaturalRow η z)
    (W₁ W₂:ℝ→ℂ)(pool:α→HeckeIdeals)(β:α→HeckeIdeal→ℂ)(P:α→ℝ)
    (X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂)(hP:∀i,0<P i):
    polynomial F.character false W₁ X₁ 0 0*polynomial F.character false W₂ X₂ 0 0*
      ∏i,naturalSlot F.character (pool i) (β i) (P i)=
      CenteredMomentRetainedEnergy.positiveSlotRow η
        (fixedBadMask*ConcretePrimeRowBridge.idealGenerator 1) 1 z
        W₁ W₂ pool β P 0 X₁ X₂:=by
  rw [natural_unit_mask_positive F]
  have hh:=positiveSlotRow_eq_product η F.character fixedBadMask 1 z
    (by simpa using F.element) W₁ W₂ pool β P X₁ X₂ 0 0 hX₁ hX₂ hP
  rw [twistProfile_zero,twistProfile_zero] at hh
  rw [hh]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hs:=CenteredMomentRayMaskedFloor.natural_slot_eq F (pool i) (β i) (P i) 0
  rw [show heightCoefficient (β i) 0=β i by
    funext I
    simp only [heightCoefficient,Complex.ofReal_zero,mul_zero,Complex.cpow_zero,mul_one]] at hs
  exact hs

section
variable (η:Character) (r:Radial) (hz:∀z,r.keep z→z≠0) (F:Finset α) (W₁ W₂:ℝ→ℂ)
  (pool:α→HeckeIdeals) (β:α→HeckeIdeal→ℂ) (P:α→ℝ) (X₁ X₂:ℝ) (hX₁:0<X₁) (hX₂:0<X₂)
include hz hX₁ hX₂

lemma natural_radial_eq_energy (hP:∀i,0<P i):
    radialEnergy (fun z=>polynomial (naturalCharacter η z) false W₁ X₁ 0 0*
      polynomial (naturalCharacter η z) false W₂ X₂ 0 0*
      ∏i,naturalSlot (naturalCharacter η z) (pool i) (β i) (P i))
      r.keep r.profile r.scale=
    CenteredMomentInductionEnergy.energy η
      (fixedBadMask*ConcretePrimeRowBridge.idealGenerator 1) 1 0 W₁ W₂ pool β P
      X₁ X₂ r.keep r.profile r.scale:=by
  unfold radialEnergy CenteredMomentInductionEnergy.energy
  apply tsum_congr
  intro z
  by_cases hk:r.keep z
  · simp only [ite_eq_left hk,naturalCharacter_eq η z <| hz z hk]
    rw [natural_product_eq_positive (naturalRow η z <| hz z hk) W₁ W₂ pool β P X₁ X₂ hX₁ hX₂ hP]
  · simp only [ite_eq_right hk]

omit [Fintype α] in
lemma natural_subset_radial_eq_energy (hP:∀i∈F,0<P i):
    radialEnergy (fun z=>polynomial (naturalCharacter η z) false W₁ X₁ 0 0*
      polynomial (naturalCharacter η z) false W₂ X₂ 0 0*
      ∏i∈F,naturalSlot (naturalCharacter η z) (pool i) (β i) (P i))
      r.keep r.profile r.scale=
    CenteredMomentInductionEnergy.energy η
      (fixedBadMask*ConcretePrimeRowBridge.idealGenerator 1) 1 0 W₁ W₂
      (fun i:F=>pool i) (fun i:F=>β i) (fun i:F=>P i) X₁ X₂ r.keep r.profile r.scale:=by
  have hh:=natural_radial_eq_energy (α:=F) η r hz W₁ W₂
    (fun i:F=>pool i) (fun i:F=>β i) (fun i:F=>P i) X₁ X₂ hX₁ hX₂
    fun i=>hP i i.property
  have hp (z:HeckeO):(∏i:F,naturalSlot (naturalCharacter η z) (pool i) (β i) (P i))=
      ∏i∈F,naturalSlot (naturalCharacter η z) (pool i) (β i) (P i):=
    Finset.prod_coe_sort F fun i:α=>naturalSlot (naturalCharacter η z) (pool i) (β i) <| P i
  simp_rw [hp] at hh
  exact hh

end
open CenteredMomentDivisorAllocation CenteredMomentDivisorRaw CenteredMomentRetainedProfile
open CenteredMomentCommonAllocationSum

section
variable (η:Character) (r:Radial) (hz:∀z,r.keep z→z≠0) (D:HeckeIdeal)
  (a:Allocation D (Finset.univ:Finset (α⊕Fin 2))) (V₁ V₂:Plain) (pool:α→HeckeIdeals)
  (β:α→HeckeIdeal→ℂ) (P:α→ℝ) (hP:∀i,0<P i) (t X₁ X₂:ℝ) (hX₁:0<X₁) (hX₂:0<X₂)
  (D₁ D₂:HeckeIdeals) (J:Finset α)

def allocatedEnergy :ℝ:=
  CenteredMomentInductionEnergy.energy (ι := ↥(liveIndices D a\J)) η
    (fixedBadMask*ConcretePrimeRowBridge.idealGenerator (1:HeckeIdeal)) 1 0
    (V₁.profile (rawScale D a X₁ 0) (rawScale_pos D a X₁ hX₁ 0) t)
    (V₂.profile (rawScale D a X₂ 1) (rawScale_pos D a X₂ hX₂ 1) t)
    (fun i:↥(liveIndices D a\J)=>pool i) (fun i:↥(liveIndices D a\J)=>heightCoefficient (β i) t)
    (fun i:↥(liveIndices D a\J)=>P i)
    (clippedScale (rawScale D a X₁ 0)/𝒩 (∏I∈D₁,I))
    (clippedScale (rawScale D a X₂ 1)/𝒩 (∏I∈D₂,I))
    r.keep r.profile r.scale

include hz hP in
lemma child_radial_eq_energy (hD₁:∀I∈D₁,I≠0)(hD₂:∀I∈D₂,I≠0):
    radialEnergy (fun z=>child (α:=α) (naturalCharacter η z) D a V₁ V₂ pool β P
      t X₁ X₂ hX₁ hX₂ D₁ D₂ J) r.keep r.profile r.scale=
      allocatedEnergy η r D a V₁ V₂ pool β P t X₁ X₂ hX₁ hX₂ D₁ D₂ J:=by
  have hd₁:0<𝒩 (∏I∈D₁,I):=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| Finset.prod_ne_zero_iff.mpr hD₁
  exact natural_subset_radial_eq_energy η r hz (liveIndices D a\J)
    (V₁.profile (rawScale D a X₁ 0) (rawScale_pos D a X₁ hX₁ 0) t)
    (V₂.profile (rawScale D a X₂ 1) (rawScale_pos D a X₂ hX₂ 1) t)
    pool (fun i=>heightCoefficient (β i) t) P
    (clippedScale (rawScale D a X₁ 0)/𝒩 (∏I∈D₁,I))
    (clippedScale (rawScale D a X₂ 1)/𝒩 (∏I∈D₂,I))
    (div_pos (by unfold clippedScale;positivity) hd₁)
    (div_pos (by unfold clippedScale;positivity) <| by
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| Finset.prod_ne_zero_iff.mpr hD₂) fun i _=>hP i

end

section
variable (s:Input α) (τ:Character) (v:ℝ) (C R:HeckeIdeal) (B:actualAllocations s.pools C)
  (D:HeckeIdeal)
  (a:Allocation D (Finset.univ:Finset (CenteredMomentCommonProfile.liveIndices B.val⊕Fin 2)))
  (V₁ V₂:Plain) (r:Radial) (hz:∀z,r.keep z→z≠0) (left:Bool) (D₁ D₂:HeckeIdeals)
  (J:Finset <| CenteredMomentCommonProfile.liveIndices B.val)

def commonAllocatedEnergy :ℝ:=
  let d:=commonData (withHeight s τ v) C R B
  if left then allocatedEnergy τ r D a V₁ V₂ d.slots d.coefficient d.P
    v d.X₁ d.X₂ d.X₁_pos d.X₂_pos D₁ D₂ J
  else allocatedEnergy τ r D a V₁ V₂ d.slots d.coefficient d.P
    v d.Y₁ d.Y₂ d.Y₁_pos d.Y₂_pos D₁ D₂ J

include hz in
lemma commonChild_energy (hD₁:∀I∈D₁,I≠0)(hD₂:∀I∈D₂,I≠0):
    radialEnergy (commonChild s τ v C R B D a V₁ V₂ left · D₁ D₂ J)
      r.keep r.profile r.scale=commonAllocatedEnergy s τ v C R B D a V₁ V₂ r left D₁ D₂ J:=by
  let d:=commonData (withHeight s τ v) C R B
  cases left
  · exact child_radial_eq_energy τ r hz D a V₁ V₂ d.slots d.coefficient d.P d.P_pos
      v d.Y₁ d.Y₂ d.Y₁_pos d.Y₂_pos D₁ D₂ J hD₁ hD₂
  · exact child_radial_eq_energy τ r hz D a V₁ V₂ d.slots d.coefficient d.P d.P_pos
      v d.X₁ d.X₂ d.X₁_pos d.X₂_pos D₁ D₂ J hD₁ hD₂

end
open CenteredMomentRadialEligibleEnergy

theorem actual_common_from_energy (b M:α→ℝ)(hM:∀i,0≤M i)(ε:ℝ)(hε:0<ε):
    ∃C₀:ℝ,0<C₀ ∧ ∀s:Input α,(∀i,s.hi i≤b i)→(∀i,s.M i≤M i)→
    ∀(τ:Character)(v:ℝ)(C R:HeckeIdeal),R≠0→∀B:actualAllocations s.pools C,
    ∀(L:HeckeIdeal)(a:Allocation L (Finset.univ:Finset (CenteredMomentCommonProfile.liveIndices B.val⊕Fin 2))),
    ∀V₁ V₂:Plain,V₁.W=s.W₁→V₂.W=s.W₂→∀r:Radial,(∀z,r.keep z→z≠0)→
    ∀E₁ E₂:ℝ,0≤E₁→0≤E₂→
    (∀left:Bool,∀D₁∈CompletedGauss.primeSupport (R*C) |>.powerset,
      ∀D₂∈CompletedGauss.primeSupport (R*C) |>.powerset,∀J∈liveIndices L a |>.powerset,
      commonAllocatedEnergy s τ v C R B L a V₁ V₂ r left D₁ D₂ J≤(if left then E₁ else E₂))→
    childEnergy (commonData (withHeight s τ v) C R B) r L a≤
      C₀*𝒩 (R*C).radical^ε*(E₁+E₂):=by
  obtain ⟨C₀,hC₀,hbound⟩:=actual_common_radial_energy b M hM ε hε
  refine ⟨C₀,hC₀,?_⟩
  intro s hhi hMs τ v C R hR B L a V₁ V₂ hV₁ hV₂ r hz E₁ E₂ hE₁ hE₂ he
  apply hbound s hhi hMs τ v C R hR B L a V₁ V₂ hV₁ hV₂ r hz E₁ E₂ hE₁ hE₂
  · intro D₁ hD₁ D₂ hD₂ J hJ
    rw [commonChild_energy s τ v C R B L a V₁ V₂ r hz true D₁ D₂ J
      (fun I hi=>support_prime (R*C) I (Finset.mem_powerset.mp hD₁ hi) |>.ne_zero)
      fun I hi=>support_prime (R*C) I (Finset.mem_powerset.mp hD₂ hi) |>.ne_zero]
    apply he <;> assumption
  · intro D₁ hD₁ D₂ hD₂ J hJ
    rw [commonChild_energy s τ v C R B L a V₁ V₂ r hz false D₁ D₂ J
      (fun I hi=>support_prime (R*C) I (Finset.mem_powerset.mp hD₁ hi) |>.ne_zero)
      fun I hi=>support_prime (R*C) I (Finset.mem_powerset.mp hD₂ hi) |>.ne_zero]
    apply he <;> assumption

end OAI.SevenEighths.CenteredMomentEnergyAllocatedChildren
